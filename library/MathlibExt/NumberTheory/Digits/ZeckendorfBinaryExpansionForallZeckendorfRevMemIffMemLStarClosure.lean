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
public import MathlibExt.NumberTheory.Digits.ZeckendorfReversal

/-!
# Reversals and the Zeckendorf closure

`forall_zeckendorfRev_mem_iff_mem_lStarClosure` characterizes nonzero members of the closure
by their finite reversals.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

variable {L : List ℕ} {ε : ℕ → ℕ}

private theorem rev_apply (n j : ℕ) :
    zeckendorfRev n ε j = if j < n then ε (n - 1 - j) else 0 := by
  simp [zeckendorfRev, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_range]

private theorem theta_apply (m j : ℕ) :
    periodicTheta L m j = if j < m then L.getD ((m - 1 - j) % L.length) 0 else 0 := by
  simp [periodicTheta, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_range]

private abbrev Block := (ℕ →₀ ℕ) × ℕ × ℕ

private theorem block_digits {t : Block} (ht : IsLBlock L t.1 t.2.1 t.2.2) (j : ℕ) :
    (j ∉ Set.Ico t.2.1 t.2.2 → t.1 j = 0) ∧
    (t.2.1 < j → t.1 j = periodicTheta L t.2.2 j) ∧
    (t.2.1 = j → t.1 j ≤ periodicTheta L t.2.2 j ∧
      (0 < j → t.1 j < periodicTheta L t.2.2 j)) := by
  obtain ⟨_, hlt, h⟩ := ht
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb, hc⟩
  · rw [hb, ha]
    refine ⟨fun hj => ?_, fun _ => rfl, fun hj => ⟨le_rfl, fun h => by omega⟩⟩
    rw [theta_apply, ite_eq_right (fun h => hj ⟨Nat.zero_le _, h⟩)]
  · have eq (h : t.2.1 < j) : t.1 j = periodicTheta L t.2.2 j := by
      simpa [Finsupp.filter_apply, h] using DFunLike.congr_fun ha j
    refine ⟨fun hj => ?_, eq, fun hj => by subst j; exact ⟨hb.le, fun _ => hb⟩⟩
    by_cases h : j < t.2.1
    · simpa [Finsupp.filter_apply, h] using DFunLike.congr_fun hc j
    have hu : ¬ j < t.2.2 := fun h' => hj ⟨le_of_not_gt h, h'⟩
    rw [eq (by omega), theta_apply, ite_eq_right hu]

-- The current block continues precisely while the digits agree with its maximum.
private def start (L : List ℕ) (ε : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if ε i = maxLStarBlock L (start L ε i) i then start L ε i else i + 1

private theorem start_spec (i : ℕ) :
    start L ε i ≤ i ∧ ∀ j, start L ε i ≤ j → j < i →
      start L ε j = start L ε i ∧ ε j = maxLStarBlock L (start L ε i) j := by
  induction i with
  | zero => simp [start]
  | succ i ih =>
    rw [start]
    split
    next h =>
      refine ⟨Nat.le.step ih.1, fun j hj hji => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hji) with hlt | rfl
      · exact ih.2 j hj hlt
      · exact ⟨rfl, h⟩
    next => exact ⟨le_rfl, fun _ h h' => False.elim (h'.not_ge h)⟩

private theorem digit_bound (he : L.getD 0 0 ≠ 0) {n : ℕ}
    (hr : zeckendorfRev n ε ∈ periodicZeckendorfCollection L) (i : ℕ) (hi : i < n) :
    ε i ≤ maxLStarBlock L (start L ε i) i := by
  classical
  obtain ⟨bs, hb, hp, hs⟩ := hr
  let : Std.Symm (fun a b : Block => a.2.2 ≤ b.2.1 ∨ b.2.2 ≤ a.2.1) :=
    ⟨fun _ _ h => h.symm⟩
  have nd : bs.Nodup := hp.imp_of_mem fun {a b} ha _ h e => by
    subst b
    exact (hb a ha).2.1.not_ge (h.elim id id)
  have sum (j : ℕ) : zeckendorfRev n ε j = ∑ t ∈ bs.toFinset, t.1 j := by
    rw [hs, ← List.sum_toFinset Prod.fst nd, Finsupp.finsetSum_apply]
  have atBlock (t : Block) (ht : t ∈ bs) (j : ℕ) (hl : t.2.1 ≤ j) (hu : j < t.2.2) :
      zeckendorfRev n ε j = t.1 j := by
    rw [sum]
    refine Finset.sum_eq_single_of_mem t (List.mem_toFinset.mpr ht) fun u hu' hut => ?_
    have hm := List.mem_toFinset.mp hu'
    apply (block_digits (hb u hm) j).1
    rintro ⟨h₁, h₂⟩
    rcases hp.forall hm ht hut with h | h <;> omega
  have bound (t : Block) (ht : t ∈ bs) (hl : t.2.1 < n) : t.2.2 ≤ n := by
    by_contra! h
    have e := atBlock t ht (t.2.2 - 1) (by omega) (by omega)
    rw [(block_digits (hb t ht) _).2.1 (by omega), theta_apply, ite_eq_left (by omega),
      Nat.sub_self, Nat.zero_mod, rev_apply, ite_eq_right (by omega)] at e
    exact he e.symm
  -- At a cut between integer blocks the next digit begins a fresh maximal pattern.
  have scan (k : ℕ) (hk : k < n) (j : ℕ) (hj : k + j + 1 = n) :
      (∀ t ∈ bs, t.2.1 ≤ j → j < t.2.2 → start L ε k + t.2.2 = n) ∧
      ((∀ t ∈ bs, ¬ (t.2.1 ≤ j ∧ j < t.2.2)) → start L ε k = k) := by
    induction k generalizing j with
    | zero =>
      refine ⟨fun t ht hl hu => ?_, fun _ => rfl⟩
      have := bound t ht (by omega)
      rw [start]
      omega
    | succ k ih =>
      obtain ⟨prev, gap⟩ := ih (by omega) (j + 1) (by omega)
      have rev : zeckendorfRev n ε (j + 1) = ε k := by
        rw [rev_apply, ite_eq_left (by omega), show n - 1 - (j + 1) = k by omega]
      rw [start]
      by_cases occ : ∃ t ∈ bs, t.2.1 ≤ j + 1 ∧ j + 1 < t.2.2
      · obtain ⟨t, ht, hl, hu⟩ := occ
        have e := prev t ht hl hu
        have d := (atBlock t ht _ hl hu).symm.trans rev
        have θ : periodicTheta L t.2.2 (j + 1) = maxLStarBlock L (start L ε k) k := by
          rw [theta_apply, ite_eq_left hu, maxLStarBlock_of_le (by omega),
            show t.2.2 - 1 - (j + 1) = k - start L ε k by omega]
        rcases lt_or_eq_of_le hl with h | h
        · rw [ite_eq_left (d.symm.trans (((block_digits (hb t ht) _).2.1 h).trans θ))]
          refine ⟨fun u hu' h₁ h₂ => ?_, fun hg => False.elim (hg t ht ⟨by omega, by omega⟩)⟩
          by_cases hut : u = t
          · subst u
            exact e
          rcases hp.forall hu' ht hut with h' | h' <;> omega
        · have lt := ((block_digits (hb t ht) _).2.2 h).2 (by omega)
          rw [d, θ] at lt
          rw [ite_eq_right lt.ne]
          refine ⟨fun u hu' h₁ h₂ => ?_, fun _ => rfl⟩
          by_cases hut : u = t
          · subst u
            omega
          rcases hp.forall hu' ht hut with h' | h' <;> omega
      · push Not at occ
        have hg : ∀ t ∈ bs, ¬ (t.2.1 ≤ j + 1 ∧ j + 1 < t.2.2) :=
          fun t ht h => h.2.not_ge (occ t ht h.1)
        have z : ε k = 0 := by
          rw [← rev, sum]
          exact Finset.sum_eq_zero fun t ht =>
            (block_digits (hb t (List.mem_toFinset.mp ht)) _).1 (hg t (List.mem_toFinset.mp ht))
        rw [gap hg, maxLStarBlock_of_le le_rfl, Nat.sub_self, Nat.zero_mod, z, ite_eq_right he.symm]
        refine ⟨fun t ht hl hu => ?_, fun _ => rfl⟩
        have := occ t ht (by omega)
        omega
  let j := n - 1 - i
  have hj : i + j + 1 = n := by unfold j; omega
  have rev : zeckendorfRev n ε j = ε i := by
    rw [rev_apply, ite_eq_left (by omega), show n - 1 - j = i by omega]
  rw [← rev]
  by_cases occ : ∃ t ∈ bs, t.2.1 ≤ j ∧ j < t.2.2
  · obtain ⟨t, ht, hl, hu⟩ := occ
    have := (scan i hi j hj).1 t ht hl hu
    have θ : periodicTheta L t.2.2 j = maxLStarBlock L (start L ε i) i := by
      rw [theta_apply, ite_eq_left hu, maxLStarBlock_of_le (by omega),
        show t.2.2 - 1 - j = i - start L ε i by omega]
    rw [atBlock t ht j hl hu, ← θ]
    rcases lt_or_eq_of_le hl with h | h
    · exact ((block_digits (hb t ht) j).2.1 h).le
    · exact ((block_digits (hb t ht) j).2.2 h).1
  · rw [sum, Finset.sum_eq_zero]
    · exact Nat.zero_le _
    · intro t ht
      have hm := List.mem_toFinset.mp ht
      exact (block_digits (hb t hm) j).1 fun h => occ ⟨t, hm, h⟩

private theorem closure_of_bound (hε : ε ≠ 0)
    (hle : ∀ i, ε i ≤ maxLStarBlock L (start L ε i) i) : ε ∈ lStarClosure L := by
  classical
  let drop (i : ℕ) := ε i < maxLStarBlock L (start L ε i) i
  let I : Set (ℕ × ℕ) := {p | p.1 = start L ε p.2 ∧ drop p.2}
  have sep {p q : ℕ × ℕ} (hp : p ∈ I) (hq : q ∈ I) (h : p.2 < q.2) : p.2 < q.1 := by
    rw [hq.1]
    by_contra! h'
    obtain ⟨e, d⟩ := (start_spec q.2).2 p.2 h' h
    exact hp.2.ne (by rw [e]; exact d)
  have cover (i : ℕ) (hi : ∃ j, i ≤ j ∧ drop j) : ∃ p ∈ I, i ∈ Set.Icc p.1 p.2 := by
    let j := Nat.find hi
    obtain ⟨hij, hd⟩ := Nat.find_spec hi
    refine ⟨(start L ε j, j), ⟨rfl, hd⟩, ?_, hij⟩
    change start L ε j ≤ i
    suffices ∀ k, i ≤ k → k ≤ j → start L ε k ≤ i from this j hij le_rfl
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => (start_spec i).1
    | succ k hk ih =>
      intro hkj
      have h : ¬ drop k := fun d => (Nat.find_min hi (show k < j by omega)) ⟨hk, d⟩
      rw [start, ite_eq_left ((hle k).eq_or_lt.resolve_right h)]
      exact ih (by omega)
  have blocks (x : ℕ → ℕ)
      (eq : ∀ i, (∃ j, i ≤ j ∧ drop j) → x i = ε i)
      (zero : ∀ i, ¬ (∃ j, i ≤ j ∧ drop j) → x i = 0) : IsLStarBlockSum L I x := by
    refine ⟨fun p hp => hp.1.symm ▸ (start_spec p.2).1, ?_, ?_, ?_⟩
    · intro p hp q hq hne
      apply Set.disjoint_left.mpr
      rintro i ⟨hl, hu⟩ ⟨hl', hu'⟩
      rcases lt_trichotomy p.2 q.2 with h | h | h
      · exact (sep hp hq h).not_ge (hl'.trans hu)
      · exact hne (Prod.ext (hp.1.trans (by rw [h, ← hq.1])) h)
      · exact (sep hq hp h).not_ge (hl.trans hu')
    · intro p hp
      rw [hp.1, eq p.2 ⟨_, le_rfl, hp.2⟩]
      refine ⟨fun i hi h => ?_, hp.2⟩
      rw [eq i ⟨_, h.le, hp.2⟩]
      exact ((start_spec p.2).2 i hi h).2
    · intro i hi
      apply zero
      intro h
      obtain ⟨p, hp, hm⟩ := cover i h
      exact hi p hp hm
  by_cases h : ∀ i, ∃ j, i ≤ j ∧ drop j
  · exact Or.inl ⟨hε, I, blocks ε (fun _ _ => rfl) (fun i hn => (hn (h i)).elim)⟩
  push Not at h
  let b := Nat.find h
  have last : ∀ j, b ≤ j → ¬ drop j := Nat.find_spec h
  have earlier (i : ℕ) (hi : i < b) : ∃ j, i ≤ j ∧ drop j := by
    by_contra! hn
    exact Nat.find_min h hi hn
  have sb : start L ε b = b := by
    cases eb : b with
    | zero => rfl
    | succ k =>
      obtain ⟨j, hj, hd⟩ := earlier k (by omega)
      have e : j = k := by
        have : j < b := lt_of_not_ge fun hg => last j hg hd
        omega
      subst j
      rw [start, ite_eq_right hd.ne]
  refine Or.inr ⟨b, I, blocks _ (fun i hi => ite_eq_left ?_) (fun i hi => ite_eq_right ?_), ?_, ?_⟩
  · obtain ⟨j, hj, hd⟩ := hi
    exact lt_of_not_ge fun hg => last j (hg.trans hj) hd
  · exact fun hi' => hi (earlier i hi')
  · exact fun p hp => lt_of_not_ge fun hg => last p.2 hg hp.2
  · intro i hi
    have e : start L ε i = b := by
      induction i, hi using Nat.le_induction with
      | base => exact sb
      | succ k hk ih =>
        rw [start, ite_eq_left ((hle k).eq_or_lt.resolve_right (last k hk)), ih]
    rw [← e]
    exact (hle i).eq_or_lt.resolve_right (last i hi)

-- At a boundary, reflect one block and recurse on the remaining lower indices.
private theorem rev_of_steps (n : ℕ) (cut : ℕ → Prop) (init : cut 0)
    (step : ∀ a, a < n → cut a →
      (∀ i, a ≤ i → i < n → ε i = maxLStarBlock L a i) ∨
      ∃ b, a ≤ b ∧ b < n ∧ cut (b + 1) ∧
        (∀ i, a ≤ i → i < b → ε i = maxLStarBlock L a i) ∧ ε b < maxLStarBlock L a b) :
    zeckendorfRev n ε ∈ periodicZeckendorfCollection L := by
  let μ := zeckendorfRev n ε
  have go (m : ℕ) (hm : m ≤ n) (hc : cut (n - m)) :
      ∃ bs : List Block, (∀ t ∈ bs, IsLBlock L t.1 t.2.1 t.2.2 ∧ t.2.2 ≤ m) ∧
        bs.Pairwise (fun a b => a.2.2 ≤ b.2.1 ∨ b.2.2 ≤ a.2.1) ∧
        μ.filter (· < m) = (bs.map Prod.fst).sum := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases h0 : m = 0
      · subst m
        exact ⟨[], by simp, by simp, by ext; simp⟩
      have reflect (j : ℕ) (hj : j < m) :
          μ j = ε (n - 1 - j) ∧
          periodicTheta L m j = maxLStarBlock L (n - m) (n - 1 - j) := by
        constructor
        · exact (rev_apply n j).trans (ite_eq_left (by omega))
        · rw [theta_apply, ite_eq_left hj, maxLStarBlock_of_le (by omega),
            show n - 1 - j - (n - m) = m - 1 - j by omega]
      rcases step (n - m) (by omega) hc with full | ⟨b, hab, hbn, next, mid, lt⟩
      · refine ⟨[(periodicTheta L m, 0, m)], ?_, by simp, ?_⟩
        · intro t ht
          obtain rfl := List.mem_singleton.mp ht
          exact ⟨⟨Nat.pos_of_ne_zero h0, Nat.pos_of_ne_zero h0, Or.inl ⟨rfl, rfl⟩⟩, le_rfl⟩
        · simp only [List.map_singleton, List.sum_singleton]
          ext j
          rw [Finsupp.filter_apply]
          split
          next hj =>
            rw [(reflect j hj).1, (reflect j hj).2, full _ (by omega) (by omega)]
          next hj => rw [theta_apply, ite_eq_right hj]
      · let lo := n - 1 - b
        have hlo : lo < m := by unfold lo; omega
        obtain ⟨bs, hb, hp, hs⟩ := ih lo hlo (by omega)
          (by rw [show n - lo = b + 1 by unfold lo; omega]; exact next)
        let δ := μ.filter (fun j => lo ≤ j ∧ j < m)
        have hd : IsLBlock L δ lo m := by
          refine ⟨by omega, hlo, Or.inr ⟨?_, ?_, ?_⟩⟩
          · ext j
            simp only [δ, Finsupp.filter_apply]
            by_cases h : lo < j
            · rw [ite_eq_left h, ite_eq_left h]
              by_cases hj : j < m
              · rw [ite_eq_left ⟨h.le, hj⟩, (reflect j hj).1, (reflect j hj).2,
                  mid _ (by omega) (by unfold lo at h; omega)]
              · rw [ite_eq_right (fun h' => hj h'.2), theta_apply, ite_eq_right hj]
            · rw [ite_eq_right h, ite_eq_right h]
          · rw [show δ lo = μ lo by simp [δ, hlo],
              (reflect lo hlo).1, (reflect lo hlo).2,
              show n - 1 - lo = b by unfold lo; omega]
            exact lt
          · ext j
            simp only [δ, Finsupp.filter_apply, Finsupp.zero_apply]
            split_ifs <;> first | rfl | omega
        refine ⟨(δ, lo, m) :: bs, ?_, List.pairwise_cons.mpr ⟨?_, hp⟩, ?_⟩
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact ⟨hd, le_rfl⟩
          · exact ⟨(hb t ht).1, (hb t ht).2.trans hlo.le⟩
        · exact fun t ht => Or.inr (hb t ht).2
        · rw [List.map_cons, List.sum_cons, ← hs]
          ext j
          simp only [δ, Finsupp.add_apply, Finsupp.filter_apply]
          split_ifs <;> omega
  obtain ⟨bs, hb, hp, hs⟩ := go n le_rfl (by simpa using init)
  refine ⟨bs, fun t ht => (hb t ht).1, hp, ?_⟩
  rw [← hs]
  ext j
  simp [μ, Finsupp.filter_apply, rev_apply]
  omega

private theorem rev_of_blocks (hL : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0) (n c : ℕ)
    {I : Set (ℕ × ℕ)} {x : ℕ → ℕ} (hx : IsLStarBlockSum L I x)
    (pre : ∀ i, i < c → ε i = x i)
    (ends : ∀ p ∈ I, p.2 < c ∨ n ≤ c)
    (tail : ∀ i, c ≤ i → i < n → ε i = maxLStarBlock L c i) :
    zeckendorfRev n ε ∈ periodicZeckendorfCollection L := by
  let cut (a : ℕ) := a ≤ c ∧ ∀ p ∈ I, p.1 < a → p.2 < a
  apply rev_of_steps n cut ⟨Nat.zero_le _, fun _ _ h => by omega⟩
  rintro a ha ⟨hac, clean⟩
  rcases lt_or_eq_of_le hac with h | rfl
  · by_cases occ : ∃ p ∈ I, p.1 = a
    · obtain ⟨p, hp, rfl⟩ := occ
      have ord := hx.1 p hp
      obtain ⟨mid, lt⟩ := hx.2.2.1 p hp
      have eq (i : ℕ) (hi : p.1 ≤ i) (hi' : i < p.2) (hin : i < n) :
          ε i = maxLStarBlock L p.1 i := by
        rw [pre i (by have := ends p hp; omega)]
        exact mid i hi hi'
      by_cases hn : p.2 < n
      · have hc : p.2 < c := by have := ends p hp; omega
        refine Or.inr ⟨p.2, ord, hn, ⟨hc, ?_⟩, fun i hi hi' => eq i hi hi' (by omega), ?_⟩
        · intro q hq hq'
          by_cases e : p = q
          · subst q
            omega
          by_contra! hn'
          exact Set.disjoint_left.mp (hx.2.1 hp hq e) ⟨ord, le_rfl⟩ ⟨by omega, by omega⟩
        · rw [pre _ hc]
          exact lt
      · exact Or.inl fun i hi hi' => eq i hi (by omega) hi'
    · refine Or.inr ⟨a, le_rfl, ha, ⟨h, ?_⟩, fun i hi hi' => by omega, ?_⟩
      · intro p hp hl
        have : p.1 ≠ a := fun e => occ ⟨p, hp, e⟩
        exact (clean p hp (by omega)).trans (Nat.lt_succ_self _)
      · rw [pre a h, hx.2.2.2 a, maxLStarBlock_of_le le_rfl, Nat.sub_self,
          Nat.mod_eq_of_lt (by omega : 0 < L.length)]
        · exact Nat.pos_of_ne_zero he
        · intro p hp hi
          have := hi.1
          exact occ ⟨p, hp, le_antisymm this (le_of_not_gt fun hl => hi.2.not_gt (clean p hp hl))⟩
  · exact Or.inl tail

end Helpers

/-- **Reversals characterize the nonzero elements of $\bar E^\ast$.** Let $L$ be a list of natural
numbers of length at least $2$ with nonzero first entry, let $E$ be the periodic Zeckendorf
collection determined by $L$, and let $\bar E^*$ be the closure of the collection $E^*$ determined
by $L$. For $n \in \mathbb N$ and a coefficient function $\varepsilon : \mathbb N \to \mathbb N$,
let $\mathrm{rev}_n(\varepsilon)$ be the finitely supported coefficient function whose first $n$
entries are the first $n$ entries of $\varepsilon$ in reverse order and whose other entries are
$0$. Then a nonzero coefficient function $\varepsilon : \mathbb N \to \mathbb N$ satisfies
$\mathrm{rev}_n(\varepsilon) \in E$ for every $n \in \mathbb N$ if and only if
$\varepsilon \in \bar E^*$.

This reads the source's Lemma 3 for nonzero $\varepsilon$ and counts $\bar\beta^1$, the maximal
$L^*$-block starting at the first index, as an element of $\bar E^*$. As printed (no
$\varepsilon \ne 0$, decompositions with at least one block) the lemma fails at
$\varepsilon = 0$, since $\mathrm{rev}_n(0) = 0 \in E$, and at $\varepsilon = \bar\beta^1$,
since $\mathrm{rev}_n(\bar\beta^1)$ is the maximal $L$-block $\theta^{n+1}$, which lies in $E$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Lemma 3 (`integers-2025-A25-lem-3`). -/
public theorem forall_zeckendorfRev_mem_iff_mem_lStarClosure (L : List ℕ)
    (hL : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0) {ε : ℕ → ℕ} (hε : ε ≠ 0) :
    (∀ n, zeckendorfRev n ε ∈ periodicZeckendorfCollection L) ↔ ε ∈ lStarClosure L
    := by
  constructor
  · intro h
    exact closure_of_bound hε fun i => digit_bound he (h (i + 1)) i (by omega)
  · intro h n
    rcases mem_lStarClosure_iff.mp h with ⟨_, I, hI⟩ | ⟨b, I, hI, ends, tail⟩
    · exact rev_of_blocks hL he n n hI (fun _ _ => rfl) (fun _ _ => Or.inr le_rfl)
        (fun _ hi hi' => False.elim (hi'.not_ge hi))
    · exact rev_of_blocks hL he n b hI (fun _ hi => (ite_eq_left hi).symm)
        (fun p hp => Or.inl (ends p hp)) (fun i hi _ => tail i hi)

end

end MetaMathlibExt
