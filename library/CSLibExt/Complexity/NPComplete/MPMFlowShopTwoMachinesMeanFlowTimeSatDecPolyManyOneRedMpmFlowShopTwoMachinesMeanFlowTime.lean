/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesMeanFlowTimeDefs
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# SAT reduces to two-machine multipurpose flow shop with total completion time

The theorem `satDec_polyManyOneRed_mpmFlowShopTwoMachinesMeanFlowTime` composes the reduction
from SAT to PARTITION with a construction using three stages. The first stage uses machine 0,
the second uses machine 1, and the last allows either machine.

Each input number is the difference between two job lengths. At minimum total completion time
the two jobs run on opposite machines, so choosing the machine for the longer job selects a
side of the partition. Two additional jobs force equal loads at the chosen cost bound.
The reduction processes the binary input one number at a time in polynomial space and time.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesMeanFlowTime

open Finset Partition
open MPMFlowShopThreeMachines (MPMFlowShopInstance machineSet)

-- For the unscaled pairs, load is the sum of all lengths and cost is the minimum sum
-- of completion times. Adding a pair increases cost by the new load.
private structure JobPairData where
  weights : List ℕ
  load : ℕ
  cost : ℕ

private def nextLength (b : JobPairData) := 2 * (b.load + b.cost) + 1

private def addPair (a : ℕ) (b : JobPairData) : JobPairData :=
  let p := nextLength b
  let load := b.load + 2 * p + a
  ⟨(p + a) :: p :: b.weights, load, b.cost + load⟩

private def pairs : List ℕ → JobPairData
  | [] => ⟨[], 0, 0⟩
  | a :: xs => addPair a (pairs xs)

private def duration (ps : List ℕ) (j : Fin ps.length) := ps[j.val]

private def Separate {ps : List ℕ} (m : Fin ps.length → Bool) (s : Fin ps.length → ℕ) :=
  ∀ j k, j ≠ k → m j = m k →
    s j + duration ps j ≤ s k ∨ s k + duration ps k ≤ s j

private def Within {ps : List ℕ} (m : Fin ps.length → Bool) (s : Fin ps.length → ℕ) (u v : ℕ) :=
  ∀ j, s j + duration ps j ≤ if m j then u else v

private def total {ps : List ℕ} (s : Fin ps.length → ℕ) :=
  ∑ j, (s j + duration ps j)

private theorem within_load {ps : List ℕ} {m : Fin ps.length → Bool} {s : Fin ps.length → ℕ}
    {u v : ℕ} (h : Separate m s) (hw : Within m s u v) : ps.sum ≤ u + v := by
  classical
  let jobs (b : Bool) := univ.filter (fun j : Fin ps.length => m j = b)
  have hm (b : Bool) :
      (∑ j ∈ jobs b, duration ps j) ≤ if b then u else v := by
    let slots (j : Fin ps.length) := Ico (s j) (s j + duration ps j)
    have hd : (jobs b : Set (Fin ps.length)).PairwiseDisjoint slots := by
      intro j hj k hk hjk
      have he := h j k hjk ((mem_filter.mp hj).2.trans (mem_filter.mp hk).2.symm)
      apply disjoint_left.mpr
      intro t ht ht'
      simp only [slots, mem_Ico] at ht ht'
      omega
    have hi : (jobs b).biUnion slots ⊆ range (if b then u else v) := by
      intro x hx
      obtain ⟨j, hj, hx⟩ := mem_biUnion.mp hx
      have hj' := hw j
      rw [(mem_filter.mp hj).2] at hj'
      simp only [slots, mem_Ico] at hx
      exact mem_range.mpr (hx.2.trans_le hj')
    simpa [card_biUnion hd, slots, Nat.card_Ico] using card_le_card hi
  have hs : (∑ j : Fin ps.length, duration ps j) = ps.sum := by
    induction ps with
    | nil => simp
    | cons p ps ih => simp [Fin.sum_univ_succ, duration]
  have he := sum_filter_add_sum_filter_not (s := (univ : Finset (Fin ps.length)))
    (fun j => m j = true) (duration ps)
  simp only [Bool.not_eq_true] at he
  have ht := hm true
  have hf := hm false
  change (∑ j ∈ jobs true, duration ps j) ≤ u at ht
  change (∑ j ∈ jobs false, duration ps j) ≤ v at hf
  change (∑ j ∈ jobs true, duration ps j) + (∑ j ∈ jobs false, duration ps j) = _ at he
  omega

private theorem pairs_load (xs : List ℕ) : (pairs xs).weights.sum = (pairs xs).load := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [pairs, addPair, List.sum_cons]; omega

private theorem pairs_pos (xs : List ℕ) (j : Fin (pairs xs).weights.length) :
    0 < duration (pairs xs).weights j := by
  induction xs with
  | nil => exact Fin.elim0 j
  | cons a xs ih =>
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => ih k) k) j
    · change 0 < nextLength (pairs xs) + a
      simp [nextLength]
    · change 0 < nextLength (pairs xs)
      simp [nextLength]

-- A pair is appended in time after all the smaller pairs, on the two different machines.
private theorem appendPair {ps : List ℕ} {m : Fin ps.length → Bool} {s : Fin ps.length → ℕ}
    {u v p q : ℕ} (hs : Separate m s) (hw : Within m s u v) (b : Bool) :
    let times : Fin (p :: q :: ps).length → ℕ :=
      Fin.cons (if b then u else v) (Fin.cons (if b then v else u) s)
    let machines : Fin (p :: q :: ps).length → Bool := Fin.cons b (Fin.cons (!b) m)
    Separate machines times ∧
    Within machines times (u + if b then p else q) (v + if b then q else p) := by
  dsimp only
  constructor
  · intro j k hn he
    induction j using Fin.cases with
    | zero =>
      induction k using Fin.cases with
      | zero => exact (hn rfl).elim
      | succ k =>
        induction k using Fin.cases with
        | zero => simp at he
        | succ k =>
          right
          change b = m k at he
          simpa [duration, ← he] using hw k
    | succ j =>
      induction j using Fin.cases with
      | zero =>
        induction k using Fin.cases with
        | zero => simp at he
        | succ k =>
          induction k using Fin.cases with
          | zero => exact (hn rfl).elim
          | succ k =>
            right
            have he' : (!b) = m k := he
            cases b <;> simpa [duration, ← he'] using hw k
      | succ j =>
        induction k using Fin.cases with
        | zero =>
          left
          change m j = b at he
          simpa [duration, he] using hw j
        | succ k =>
          induction k using Fin.cases with
          | zero =>
            left
            have he' : m j = !b := he
            cases b <;> simpa [duration, he'] using hw j
          | succ k => exact hs j k (fun h => hn (h ▸ rfl)) he
  · intro j
    induction j using Fin.cases with
    | zero => cases b <;> simp [duration]
    | succ j =>
      induction j using Fin.cases with
      | zero => cases b <;> simp [duration]
      | succ j =>
        have h := hw j
        cases b <;> cases hm : m j <;> simp [duration, hm] at h ⊢ <;> omega

private theorem total_pair {ps : List ℕ} {p q : ℕ} (s : Fin (ps.length + 2) → ℕ) :
    total (ps := p :: q :: ps) s =
      s 0 + p + (s 1 + q + total (ps := ps) (fun j => s j.succ.succ)) := by
  change (∑ j : Fin (ps.length + 2), (s j + duration (p :: q :: ps) j)) = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  rfl

private theorem realizePairs {l xs : List ℕ} (h : l.Sublist xs) :
    ∃ m s u v, Separate (ps := (pairs xs).weights) m s ∧ Within m s u v ∧
      total s = (pairs xs).cost ∧ u + v = (pairs xs).load ∧
      u + xs.sum = v + 2 * l.sum := by
  have extend {l xs : List ℕ} {m s u v} (hs : Separate (ps := (pairs xs).weights) m s)
      (hw : Within m s u v) (hc : total s = (pairs xs).cost)
      (he : u + v = (pairs xs).load) (hd : u + xs.sum = v + 2 * l.sum)
      (a : ℕ) (b : Bool) :
      ∃ m' s' u' v', Separate (ps := (pairs (a :: xs)).weights) m' s' ∧
        Within m' s' u' v' ∧ total s' = (pairs (a :: xs)).cost ∧
        u' + v' = (pairs (a :: xs)).load ∧
        u' + (a :: xs).sum = v' + 2 * (if b then a :: l else l).sum := by
    let p := nextLength (pairs xs)
    have ha := appendPair (p := p + a) (q := p) hs hw b
    refine ⟨_, _, _, _, ha.1, ha.2, ?_, ?_, ?_⟩
    · change total (ps := (p + a) :: p :: (pairs xs).weights) _ =
        (pairs xs).cost + ((pairs xs).load + 2 * p + a)
      rw [total_pair]
      change (if b then u else v) + (p + a) +
        ((if b then v else u) + p + total s) = _
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    · change (u + _) + (v + _) = _ + 2 * p + a
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    · cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, List.sum_cons] <;> omega
  induction h with
  | slnil =>
    exact ⟨Fin.elim0, Fin.elim0, 0, 0, fun j => j.elim0, fun j => j.elim0,
      by simp [total, pairs], rfl, rfl⟩
  | cons a _ ih =>
    obtain ⟨m, s, u, v, hs, hw, hc, he, hd⟩ := ih
    exact extend hs hw hc he hd a false
  | cons_cons a _ ih =>
    obtain ⟨m, s, u, v, hs, hw, hc, he, hd⟩ := ih
    exact extend hs hw hc he hd a true

-- Each new length exceeds the old load plus cost. Under the cost bound, both new jobs
-- must start before either finishes, and all older jobs must finish before either finishes.
-- On each machine the older jobs therefore precede the new job.
private theorem peelPair (xs : List ℕ) (a : ℕ)
    (m : Fin ((pairs xs).weights.length + 2) → Bool)
    (s : Fin ((pairs xs).weights.length + 2) → ℕ)
    (h : Separate (ps := (pairs (a :: xs)).weights) m s)
    (hc : total (ps := (pairs (a :: xs)).weights) s ≤ (pairs (a :: xs)).cost) :
    let m' := fun j : Fin (pairs xs).weights.length => m j.succ.succ
    let s' := fun j : Fin (pairs xs).weights.length => s j.succ.succ
    let u := if m 0 then s 0 else s 1
    let v := if m 0 then s 1 else s 0
    m 0 ≠ m 1 ∧ Separate (ps := (pairs xs).weights) m' s' ∧
    Within (ps := (pairs xs).weights) m' s' u v ∧
    total (ps := (pairs (a :: xs)).weights) s =
      total s' + s 0 + s 1 + 2 * nextLength (pairs xs) + a ∧
    (pairs xs).load ≤ u + v ∧ total s' ≤ (pairs xs).cost := by
  let p := nextLength (pairs xs)
  let m' := fun j : Fin (pairs xs).weights.length => m j.succ.succ
  let s' := fun j : Fin (pairs xs).weights.length => s j.succ.succ
  have hsum : total (ps := (pairs (a :: xs)).weights) s = total s' + s 0 + s 1 + 2 * p + a := by
    change total (ps := (p + a) :: p :: (pairs xs).weights) s = _
    rw [total_pair]
    change s 0 + (p + a) + (s 1 + p + total s') = _
    omega
  have hp : s 0 + s 1 + total s' < p := by
    change total (ps := (pairs (a :: xs)).weights) s ≤
      (pairs xs).cost + ((pairs xs).load + 2 * p + a) at hc
    dsimp only [p, nextLength] at hsum hc ⊢
    omega
  have hd : m 0 ≠ m 1 := by
    intro he
    have h' := h (0 : Fin ((pairs xs).weights.length + 2))
      (1 : Fin ((pairs xs).weights.length + 2))
      (show (0 : Fin ((pairs xs).weights.length + 2)) ≠ 1 by simp) he
    change s 0 + (p + a) ≤ s 1 ∨ s 1 + p ≤ s 0 at h'
    omega
  have hs : Separate (ps := (pairs xs).weights) m' s' := by
    intro j k hjk he
    refine h j.succ.succ k.succ.succ ?_ he
    intro e
    apply hjk
    exact Fin.ext (Nat.succ.inj (Nat.succ.inj (congrArg Fin.val e)))
  have hw : Within (ps := (pairs xs).weights) m' s'
      (if m 0 then s 0 else s 1) (if m 0 then s 1 else s 0) := by
    intro j
    have hsmall : s' j + duration (pairs xs).weights j ≤ total s' :=
      single_le_sum (f := fun i => s' i + duration (pairs xs).weights i)
        (fun _ _ => Nat.zero_le _) (mem_univ j)
    have hne0 : j.succ.succ ≠ (0 : Fin ((pairs xs).weights.length + 2)) := by simp
    have hne1 : j.succ.succ ≠ (1 : Fin ((pairs xs).weights.length + 2)) :=
      fun e => by simpa using congrArg Fin.val e
    by_cases he : m' j = m 0
    · have hh := h j.succ.succ _ hne0 he
      change s' j + duration (pairs xs).weights j ≤ s 0 ∨ s 0 + (p + a) ≤ s' j at hh
      cases hm : m 0 <;> simp [he, hm] <;> omega
    · have he' : m' j = m 1 := by
        revert he hd
        cases m' j <;> cases m 0 <;> cases m 1 <;> decide
      have hh := h j.succ.succ _ hne1 he'
      change s' j + duration (pairs xs).weights j ≤ s 1 ∨ s 1 + p ≤ s' j at hh
      cases hm : m 0 <;> cases hm' : m 1 <;>
        simp [hm, hm', he'] at hd ⊢ <;> omega
  have hl := within_load hs hw
  rw [pairs_load] at hl
  refine ⟨hd, hs, hw, hsum, hl, ?_⟩
  change total (ps := (pairs (a :: xs)).weights) s ≤
    (pairs xs).cost + ((pairs xs).load + 2 * p + a) at hc
  change total s' ≤ (pairs xs).cost
  cases hm : m 0 <;> simp [hm] at hl <;> omega

private theorem pairs_cost (xs : List ℕ) (m s)
    (h : Separate (ps := (pairs xs).weights) m s) : (pairs xs).cost ≤ total s := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    by_contra! hc
    obtain ⟨_, hs, _, hsum, hl, _⟩ := peelPair xs a m s h hc.le
    have hsmall := ih _ _ hs
    change total s < (pairs xs).cost + ((pairs xs).load + 2 * nextLength (pairs xs) + a) at hc
    cases hm : m (0 : Fin ((pairs xs).weights.length + 2)) <;> simp [hm] at hl <;> omega

private theorem readPairs (xs : List ℕ) (m s u v)
    (h : Separate (ps := (pairs xs).weights) m s) (hw : Within m s u v)
    (hc : total s ≤ (pairs xs).cost) (hl : u + v = (pairs xs).load) :
    ∃ l : List ℕ, l.Sublist xs ∧ u + xs.sum = v + 2 * l.sum := by
  induction xs generalizing u v with
  | nil =>
    refine ⟨[], .slnil, ?_⟩
    change u + v = 0 at hl
    simp only [List.sum_nil]
    omega
  | cons a xs ih =>
    obtain ⟨hd, hs, hwin, _, hload, hcost⟩ := peelPair xs a m s h hc
    let p := nextLength (pairs xs)
    let i : Fin ((pairs xs).weights.length + 2) := 0
    let j : Fin ((pairs xs).weights.length + 2) := 1
    have h₀ := hw i
    have h₁ := hw j
    change s i + (p + a) ≤ (if m i then u else v) at h₀
    change s j + p ≤ (if m j then u else v) at h₁
    change u + v = (pairs xs).load + 2 * p + a at hl
    change m i ≠ m j at hd
    change (pairs xs).load ≤ (if m i then s i else s j) + (if m i then s j else s i)
      at hload
    change Within _ _ (if m i then s i else s j) (if m i then s j else s i) at hwin
    cases hm : m i
    · have hm' : m j = true := by cases he : m j <;> simp [he, hm] at hd ⊢
      simp only [hm, hm', Bool.false_eq_true, ↓reduceIte] at hload hwin h₀ h₁
      obtain ⟨l, hl', he⟩ := ih _ _ _ _ hs hwin hcost (by omega)
      exact ⟨l, hl'.cons a, by simp only [List.sum_cons]; omega⟩
    · have hm' : m j = false := by cases he : m j <;> simp [he, hm] at hd ⊢
      simp only [hm, hm', Bool.false_eq_true, ↓reduceIte] at hload hwin h₀ h₁
      obtain ⟨l, hl', he⟩ := ih _ _ _ _ hs hwin hcost (by omega)
      exact ⟨a :: l, hl'.cons_cons a, by simp only [List.sum_cons]; omega⟩

/-! ### The three-stage flow shop -/

private abbrev shop (ps : List ℕ) (d P K : ℕ) : MPMFlowShopInstance :=
  ((3, [P, 0, P] :: [0, P, P] :: ps.map (fun p => [0, 0, d * p]), K), [[0], [1], [0, 1]])

private theorem shop_wellFormed (ps : List ℕ) (d P K : ℕ) (hk : 0 < K) :
    WellFormed (shop ps d P K) := by
  classical
  refine ⟨⟨by change 0 < 3; decide, ?_, hk⟩, rfl, ?_, ?_⟩
  · simp
  · simp
  · change ([[0], [1], [0, 1]] : List (List ℕ)).map List.toFinset |>.Nodup
    decide

private abbrev Job (ps : List ℕ) := Fin (ps.length + 2)

private def tlen (ps : List ℕ) (d P : ℕ) (p : Fin 3) (j : Job ps) :=
  if p = 0 then if j = 0 then P else 0
  else if p = 1 then if j = 1 then P else 0
  else if j.val < 2 then P else d * ps.getD (j.val - 2) 0

private theorem tlen_shop (ps : List ℕ) (d P K : ℕ) (p : Fin 3) (j : Job ps) :
    FlowShopScheduling.len (shop ps d P K).1 p
      (Fin.cast (by simp) j) = tlen ps d P p j := by
  unfold FlowShopScheduling.len
  change (([P, 0, P] :: [0, P, P] :: ps.map (fun p => [0, 0, d * p])).getD
    j.val []).getD p.val 0 = _
  induction j using Fin.cases with
  | zero => fin_cases p <;> rfl
  | succ j =>
    induction j using Fin.cases with
    | zero => fin_cases p <;> rfl
    | succ j =>
      have h0 : j.succ.succ ≠ (0 : Job ps) := fun h => by simpa using congrArg Fin.val h
      have h1 : j.succ.succ ≠ (1 : Job ps) := fun h => by simpa using congrArg Fin.val h
      fin_cases p <;>
        simp [tlen, h0, h1, j.isLt]

private def allowed {n : ℕ} (m : Fin n → Bool) (p : Fin 3) (j : Fin n) : Bool :=
  if p = 0 then false else if p = 1 then true else m j

private def ShopSchedule (ps : List ℕ) (d P K : ℕ) (s : Fin 3 → Job ps → ℕ)
    (m : Job ps → Bool) : Prop :=
  (∀ j, s 0 j + tlen ps d P 0 j ≤ s 1 j) ∧
  (∀ j, s 1 j + tlen ps d P 1 j ≤ s 2 j) ∧
  (∀ p j q k, (p, j) ≠ (q, k) → allowed m p j = allowed m q k →
    (s p j + tlen ps d P p j ≤ s q k ∨ s q k + tlen ps d P q k ≤ s p j) ∧
    s p j ≠ s q k) ∧
  ∑ j, (s 2 j + tlen ps d P 2 j) ≤ K

private theorem shop_feasible (ps : List ℕ) (d P K : ℕ) :
    MPMFlowShopTwoMachinesMeanFlowTimeFeasible (shop ps d P K) ↔
      ∃ s m, ShopSchedule ps d P K s m := by
  classical
  let e : Job ps ≃ Fin (shop ps d P K).1.2.1.length := finCongr (by simp)
  have hlen (p : Fin 3) (j : Job ps) :
      FlowShopScheduling.len (shop ps d P K).1 p (e j) = tlen ps d P p j :=
    tlen_shop ps d P K p j
  have hm (a : Fin 3 → Job ps → ℕ) (ha : ∀ p j, a p j ∈ machineSet (shop ps d P K) p) :
      ∀ p j, a p j = (allowed (fun k => decide (a 2 k = 1)) p j).toNat := by
    intro p j
    have h := ha p j
    fin_cases p
    · simpa [allowed, machineSet, shop] using h
    · simpa [allowed, machineSet, shop] using h
    · have h' : a 2 j = 0 ∨ a 2 j = 1 := by simpa [machineSet] using h
      rcases h' with h' | h' <;> simp [allowed, h']
  constructor
  · rintro ⟨σ, a, ⟨ha, hn, ho⟩, hi, hc⟩
    let s (p : Fin 3) (j : Job ps) := σ p (e j)
    let m (j : Job ps) := decide (a 2 (e j) = 1)
    have he := hm (fun p j => a p (e j)) (fun p j => ha p (e j))
    refine ⟨s, m, ?_, ?_, ?_, ?_⟩
    · intro j
      simpa [s, hlen] using ho (0 : Fin 3) (by change 1 < 3; decide) (e j)
    · intro j
      simpa [s, hlen] using ho (1 : Fin 3) (by change 2 < 3; decide) (e j)
    · intro p j q k hne hEq
      have hn' : (p, e j) ≠ (q, e k) := by
        intro h
        exact hne (by simpa using h)
      have ha' : a p (e j) = a q (e k) := (he p j).trans ((congrArg Bool.toNat hEq).trans
        (he q k).symm)
      simpa [s, hlen] using And.intro (hn p (e j) q (e k) hn' ha') (hi p (e j) q (e k) hn' ha')
    · have hh := hc (2 : Fin 3) rfl
      rw [← e.sum_comp (fun j => σ 2 j + FlowShopScheduling.len (shop ps d P K).1 2 j)] at hh
      simpa [s, hlen, Function.comp_def] using hh
  · rintro ⟨s, m, h0, h1, hn, hc⟩
    let a (p : Fin 3) (j : Job ps) := (allowed m p j).toNat
    have hlen' (p : Fin 3) (j : Fin (shop ps d P K).1.2.1.length) :
        FlowShopScheduling.len (shop ps d P K).1 p j = tlen ps d P p (e.symm j) := by
      rw [← hlen, e.apply_symm_apply]
    refine ⟨fun p j => s p (e.symm j), fun p j => a p (e.symm j), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro p j
      fin_cases p
      · simp [a, allowed, machineSet, shop]
      · simp [a, allowed, machineSet, shop]
      · simp [a, allowed, machineSet, shop]
    · intro p j q k hne he
      have hj : (p, e.symm j) ≠ (q, e.symm k) := by
        intro h
        exact hne (by simpa using h)
      have he' : allowed m p (e.symm j) = allowed m q (e.symm k) := by
        change (allowed m p (e.symm j)).toNat = (allowed m q (e.symm k)).toNat at he
        cases hp : allowed m p (e.symm j) <;> cases hq : allowed m q (e.symm k) <;>
          simp [hp, hq] at he ⊢
      rw [hlen', hlen']
      exact (hn p (e.symm j) q (e.symm k) hj he').1
    · intro p hp j
      rw [hlen']
      change p.val + 1 < 3 at hp
      fin_cases p
      · exact h0 (e.symm j)
      · exact h1 (e.symm j)
      · exact (Nat.lt_irrefl 3 hp).elim
    · intro p j q k hne he
      have hj : (p, e.symm j) ≠ (q, e.symm k) := by
        intro h
        exact hne (by simpa using h)
      have he' : allowed m p (e.symm j) = allowed m q (e.symm k) := by
        change (allowed m p (e.symm j)).toNat = (allowed m q (e.symm k)).toNat at he
        cases hp : allowed m p (e.symm j) <;> cases hq : allowed m q (e.symm k) <;>
          simp [hp, hq] at he ⊢
      exact (hn p (e.symm j) q (e.symm k) hj he').2
    · intro p hp
      have hp' : p = (2 : Fin 3) := Fin.ext (Nat.succ.inj hp)
      subst p
      rw [← e.sum_comp (fun j => s 2 (e.symm j) + FlowShopScheduling.len (shop ps d P K).1 2 j)]
      simpa [hlen, Function.comp_def] using hc

private theorem tlen_ordinary (ps : List ℕ) (d P : ℕ) (j : Fin ps.length) :
    tlen ps d P 2 j.succ.succ = d * duration ps j := by
  simp [tlen, duration, j.isLt]

private theorem shop_backward (xs : List ℕ) (d r : ℕ) (hdr : r < d) :
    let b := pairs xs
    let B := d * (b.cost + b.load) + r
    let P := B + 1
    (∃ s m, ShopSchedule b.weights d P (4 * P + B) s m) → PartitionFeasible xs := by
  dsimp only
  let b := pairs xs
  let B := d * (b.cost + b.load) + r
  let P := B + 1
  intro H
  change ∃ s m, ShopSchedule b.weights d P (4 * P + B) s m at H
  obtain ⟨s, m, h0, h1, hsep, hc⟩ := H
  let x := s 0 0
  let y := s 1 1
  let z := s 1 0
  let f (j : Fin b.weights.length) := s 2 j.succ.succ
  let M (j : Fin b.weights.length) := m j.succ.succ
  let C := ∑ j : Fin b.weights.length, (f j + d * duration b.weights j)
  have hc' : s 2 0 + P + (s 2 1 + P) + C ≤ 4 * P + B := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hc
    change s 2 0 + P + (s 2 1 + P + _) ≤ 4 * P + B at hc
    simpa [tlen_ordinary, C, f, Nat.add_assoc] using hc
  have hx : x + P ≤ z := by simpa [x, z, tlen] using h0 0
  have hy : y + P ≤ s 2 1 := by simpa [y, tlen] using h1 1
  have hz : z ≤ s 2 0 := by simpa [z, tlen] using h1 0
  have hbound : x + y + C ≤ B := by omega
  have hz' : y + P ≤ z := by
    have h := (hsep 1 1 1 0 (by simp) (by simp [allowed])).1
    change y + P ≤ z ∨ z + 0 ≤ y at h
    unfold P
    omega
  have hx' : x + P ≤ s 2 1 := by
    cases hm : m 1
    · have h := (hsep 0 0 2 1 (by simp) (by simp [allowed, hm])).1
      change x + P ≤ s 2 1 ∨ s 2 1 + P ≤ x at h
      unfold P
      omega
    · have h := (hsep 1 0 2 1 (by simp) (by simp [allowed, hm])).1
      change z + 0 ≤ s 2 1 ∨ s 2 1 + P ≤ z at h
      unfold P
      omega
  -- Each of the first two jobs finishes at or after max x y + 2 * P.
  have hbudget : C + 2 * max x y ≤ B := by
    rcases le_total x y with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  have hd : 0 < d := by omega
  let g (j : Fin b.weights.length) := f j / d
  let U := y / d
  let V := x / d
  have hS : Separate (ps := b.weights) M g := by
    intro j k hjk hm
    have hn : ((2 : Fin 3), j.succ.succ) ≠ (2, k.succ.succ) :=
      fun h => hjk (by simpa using congrArg Prod.snd h)
    have h := (hsep 2 j.succ.succ 2 k.succ.succ hn (by simpa [allowed] using hm)).1
    simp only [tlen_ordinary] at h
    rcases h with h | h
    · left
      have hh := Nat.div_le_div_right (c := d) h
      simpa only [Nat.add_mul_div_left _ _ hd, f, g] using hh
    · right
      have hh := Nat.div_le_div_right (c := d) h
      simpa only [Nat.add_mul_div_left _ _ hd, f, g] using hh
  have hW : Within (ps := b.weights) M g U V := by
    intro j
    have hj : f j + d * duration b.weights j ≤ C :=
      single_le_sum (f := fun i => f i + d * duration b.weights i)
        (fun _ _ => Nat.zero_le _) (mem_univ j)
    cases hm : M j
    · have h := (hsep 2 j.succ.succ 0 0 (by simp) (by simpa [allowed, M] using hm)).1
      change s 2 j.succ.succ + tlen b.weights d P 2 j.succ.succ ≤ x ∨
        x + P ≤ s 2 j.succ.succ at h
      rw [tlen_ordinary] at h
      have hh : f j + d * duration b.weights j ≤ x := by
        change f j + _ ≤ _ ∨ _ ≤ f j at h
        omega
      simpa [hm, g, V, Nat.add_mul_div_left _ _ hd] using Nat.div_le_div_right (c := d) hh
    · have h := (hsep 2 j.succ.succ 1 1 (by simp) (by simpa [allowed, M] using hm)).1
      change s 2 j.succ.succ + tlen b.weights d P 2 j.succ.succ ≤ y ∨
        y + P ≤ s 2 j.succ.succ at h
      rw [tlen_ordinary] at h
      have hh : f j + d * duration b.weights j ≤ y := by
        change f j + _ ≤ _ ∨ _ ≤ f j at h
        omega
      simpa [hm, g, U, Nat.add_mul_div_left _ _ hd] using Nat.div_le_div_right (c := d) hh
  have hC : d * total (ps := b.weights) g ≤ C := by
    rw [total, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [Nat.mul_add, Nat.mul_comm d (g j)]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have hUV : d * max U V ≤ max x y := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hd).mp
      (max_le (Nat.div_le_div_right (le_max_right x y)) (Nat.div_le_div_right (le_max_left x y)))
  -- Rounding down preserves separation because each ordinary duration is a multiple
  -- of d. The available slack r is too small to pay for even one extra unit after scaling.
  have htot : total (ps := b.weights) g + 2 * max U V ≤ b.cost + b.load := by
    by_contra! h
    have hh := Nat.mul_le_mul_left d (Nat.succ_le_of_lt h)
    have hh' : d * (b.cost + b.load) + d ≤
        d * total (ps := b.weights) g + 2 * (d * max U V) := by
      convert hh using 1
      ring
    unfold B at hbudget
    omega
  have hmin := pairs_cost xs M g hS
  have hwork := within_load hS hW
  rw [pairs_load] at hwork
  change b.cost ≤ total (ps := b.weights) g at hmin
  change b.load ≤ U + V at hwork
  have hU := le_max_left U V
  have hV := le_max_right U V
  have he : U = V := by omega
  have hcost : total (ps := b.weights) g ≤ b.cost := by omega
  have hload : U + V = b.load := by omega
  obtain ⟨l, hl, hl'⟩ := readPairs xs M g U V hS hW hcost hload
  exact ⟨l, hl, by omega⟩

set_option maxHeartbeats 2500000 in
-- The separation proof splits on each operation's stage and on both job indices.
private theorem shop_forward (xs : List ℕ) (d r : ℕ)
    (hdr : r < d) (hr : ((pairs xs).weights.length + 2) ^ 2 + 2 ≤ r) :
    let b := pairs xs
    let B := d * (b.cost + b.load) + r
    let P := B + 1
    PartitionFeasible xs → ∃ s m, ShopSchedule b.weights d P (4 * P + B) s m := by
  dsimp only
  let b := pairs xs
  let B := d * (b.cost + b.load) + r
  let P := B + 1
  change PartitionFeasible xs → ∃ s m, ShopSchedule b.weights d P (4 * P + B) s m
  rintro ⟨l, hl, hbal⟩
  obtain ⟨m, g, u, v, hsep, hw, hc, huv, hdiff⟩ := realizePairs hl
  change Separate (ps := b.weights) m g at hsep
  change Within (ps := b.weights) m g u v at hw
  change total (ps := b.weights) g = b.cost at hc
  change u + v = b.load at huv
  have he : u = v := by omega
  subst v
  -- Reserve the first N times for zero-length operations. Both machines finish the
  -- ordinary jobs by X. The long operations of the two special jobs start at X and Y + 1.
  let N := b.weights.length + 2
  let X := N + d * u
  let Y := X + P
  let s0 : Job b.weights → ℕ := Fin.cons X (Fin.cons 0 (fun j => j.val + 1))
  let s1 : Job b.weights → ℕ := Fin.cons Y (Fin.cons X (fun j => j.val + 1))
  let s2 : Job b.weights → ℕ := Fin.cons (Y + 1) (Fin.cons (Y + 1) (fun j => N + d * g j))
  let a : Job b.weights → Bool := Fin.cons false (Fin.cons true m)
  let s (p : Fin 3) := if p = 0 then s0 else if p = 1 then s1 else s2
  have hN (j : Fin b.weights.length) : j.val + 1 < N := by
    unfold N
    omega
  have hd : 0 < d := by omega
  have hP : 0 < P := by unfold P; omega
  have hX (j : Fin b.weights.length) :
      N + d * g j + d * duration b.weights j ≤ X := by
    have hh := hw j
    change g j + duration b.weights j ≤ (if m j then u else u) at hh
    simp only [ite_self] at hh
    have := Nat.mul_le_mul_left d hh
    rw [Nat.mul_add] at this
    unfold X
    omega
  have hXp (j : Fin b.weights.length) : N + d * g j < X := by
    have := hX j
    have hpos : 0 < d * duration b.weights j := Nat.mul_pos hd (pairs_pos xs j)
    omega
  have hss (j k : Fin b.weights.length) (hne : j ≠ k) (hm : m j = m k) :
      (N + d * g j + d * duration b.weights j ≤ N + d * g k ∨
        N + d * g k + d * duration b.weights k ≤ N + d * g j) ∧
      N + d * g j ≠ N + d * g k := by
    have hj : 0 < d * duration b.weights j := Nat.mul_pos hd (pairs_pos xs j)
    have hk : 0 < d * duration b.weights k := Nat.mul_pos hd (pairs_pos xs k)
    rcases hsep j k hne hm with h | h
    · have := Nat.mul_le_mul_left d h
      rw [Nat.mul_add] at this
      exact ⟨.inl (by omega), by omega⟩
    · have := Nat.mul_le_mul_left d h
      rw [Nat.mul_add] at this
      exact ⟨.inr (by omega), by omega⟩
  have jcases (j : Job b.weights) : j = 0 ∨ j = 1 ∨
      ∃ k : Fin b.weights.length, j = k.succ.succ := by
    induction j using Fin.cases with
    | zero => exact .inl rfl
    | succ j =>
      induction j using Fin.cases with
      | zero => exact .inr (.inl rfl)
      | succ k => exact .inr (.inr ⟨k, rfl⟩)
  have h0 (j : Fin b.weights.length) : j.succ.succ ≠ (0 : Job b.weights) :=
    fun he => by simpa using congrArg Fin.val he
  have h1 (j : Fin b.weights.length) : j.succ.succ ≠ (1 : Job b.weights) :=
    fun he => by simpa using congrArg Fin.val he
  refine ⟨s, a, ?_, ?_, ?_, ?_⟩
  · intro j
    rcases jcases j with rfl | rfl | ⟨j, rfl⟩ <;>
      simp [s, s0, s1, tlen, h0, Y]
  · intro j
    rcases jcases j with rfl | rfl | ⟨j, rfl⟩
    · simp [s, s1, s2, tlen]
    · simp [s, s1, s2, tlen, Y]
    · simpa [s, s1, s2, tlen, h0, h1] using (hN j).le.trans (Nat.le_add_right _ _)
  · intro p j q k hne hm
    have diff : p = q → j ≠ k := fun hp e => hne (Prod.ext hp e)
    fin_cases p <;> fin_cases q <;>
      rcases jcases j with rfl | rfl | ⟨i, rfl⟩ <;>
      rcases jcases k with rfl | rfl | ⟨k₀, rfl⟩ <;>
      (try exact (hne rfl).elim) <;>
      simp [s, s0, s1, s2, a, allowed, tlen, h0, h1] at hm ⊢
    all_goals
      try
        have hij : i ≠ k₀ := fun h => diff rfl (h ▸ rfl)
        simpa [duration] using hss i k₀ hij hm
    all_goals
      try have hip := hXp i
      try have hi := hX i
      try have hni := hN i
      try have hlp := hXp k₀
      try have hl := hX k₀
      try have hnl := hN k₀
      try
        have h := diff rfl
        simp [Fin.ext_iff] at h
      simp only [duration, Y, X] at *
      omega
  · have htail : (∑ j : Fin b.weights.length,
        (N + d * g j + d * duration b.weights j)) = b.weights.length * N + d * b.cost := by
      simp only [total] at hc
      rw [← hc, Finset.mul_sum]
      have hN' : (∑ _ : Fin b.weights.length, N) = b.weights.length * N := by simp
      rw [← hN', ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hsum : (∑ j : Job b.weights, (s 2 j + tlen b.weights d P 2 j)) =
        4 * P + d * (b.cost + b.load) + (N * N + 2) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      change Y + 1 + P + (Y + 1 + P + ∑ j : Fin b.weights.length,
        (N + d * g j + tlen b.weights d P 2 j.succ.succ)) = _
      simp only [tlen_ordinary]
      rw [htail]
      unfold Y X N
      rw [← huv]
      ring
    rw [hsum]
    unfold B
    have hslack : N * N + 2 ≤ r := by simpa [N, b, pow_two] using hr
    omega

/-! ### Polynomial-time encoding -/

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polySize)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons)

private abbrev Bin (f : Bits → ℕ) := IsPolyTime fun x => encodeNat (f x)

private theorem Bin.constant (n : ℕ) : Bin (fun _ => n) := polyConst _

private theorem Bin.add {f g : Bits → ℕ} (hf : Bin f) (hg : Bin g) : Bin (fun x => f x + g x) := by
  simpa only [decode_encodeNat] using polyEncodeAdd hf hg

private theorem Bin.mul {f g : Bits → ℕ} (hf : Bin f) (hg : Bin g) : Bin (fun x => f x * g x) := by
  simpa only [decode_encodeNat] using polyEncodeMul hf hg

private theorem Bin.read {f : Bits → Bits} (hf : IsPolyTime f) :
    Bin (fun x => decodeNat (f x)) := by
  simpa only [Function.comp_def, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode] using
    hf.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat

private theorem polyLength : Bin (List.length : Bits → ℕ) := by
  unfold Bin
  apply Cslib.Complexity.Host.isPolyTime_reduction (c := UnaryNat.component false)
    (cX := .A) (cO := .O) (gX := fun _ => Cslib.Complexity.Karp.EmitSS.U)
    (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro x
  obtain ⟨v, s, h, he, _⟩ := UnaryNat.run_raw x.length [] false
    (Function.update (fun _ => []) .A (x.map fun _ => Cslib.Complexity.Karp.EmitSS.U))
    (by simp [TM2Program.cnt]) rfl rfl rfl rfl
  exact ⟨v, s, by simpa using h, by simpa using he⟩

private def slack (x : Bits) := (2 * x.length + 2) ^ 2 + 2

private theorem polySlack : Bin slack := by
  have h : Bin (fun x => x.length + x.length + 2) :=
    (polyLength.add polyLength).add (Bin.constant 2)
  simpa only [Bin, slack, pow_two, two_mul] using (h.mul h).add (Bin.constant 2)

-- The registers contain unprocessed frames, the fixed slack, load, cost, and job rows.
private def rows (r : ℕ) (b : JobPairData) : List (List ℕ) :=
  b.weights.map (fun p => [0, 0, (r + 1) * p])

private def packState (pending : Bits) (slack load cost : ℕ) (jobs : Bits) : Bits :=
  delimit pending ++ (delimit (encodeNat slack) ++ (delimit (encodeNat load) ++
    (delimit (encodeNat cost) ++ jobs)))

private def register (x : Bits) (r : ℕ) (b : JobPairData) : Bits :=
  packState x r b.load b.cost (bitEncode (rows r b))

private def numericField : ℕ → Bits → ℕ
  | 0, z => decodeNat (firstFrame z)
  | i + 1, z => numericField i (afterFrame z)

private def regRows (z : Bits) := afterFrame (afterFrame (afterFrame (afterFrame z)))

private def regFirst (z : Bits) := decodeNat (firstFrame (firstFrame z))

private def regLength (z : Bits) := 2 * (numericField 2 z + numericField 3 z) + 1

private def regNewLoad (z : Bits) := numericField 2 z + 2 * regLength z + regFirst z

private def encodedRow (x y z : ℕ) := delimit (encodeNat x) ++ delimit (encodeNat y) ++
  delimit (encodeNat z)

private theorem encodedRow_eq (x y z : ℕ) : encodedRow x y z = bitEncode [x, y, z] := by
  simp only [encodedRow, bitEncode_cons, List.append_assoc, BinaryNatEncoding.bitEncode_nat,
    show bitEncode ([] : List ℕ) = [] from rfl, List.append_nil]

private theorem polyRow {f g h : Bits → ℕ} (hf : Bin f) (hg : Bin g) (hh : Bin h) :
    IsPolyTime fun z => encodedRow (f z) (g z) (h z) := by
  simpa only [encodedRow, List.append_assoc, Function.comp_def] using
    polyPack hf (polyPack hg (hh.comp polyDelimit))

private theorem polyRegs :
    Bin (numericField 1) ∧ Bin (numericField 2) ∧ Bin (numericField 3) ∧ IsPolyTime regRows ∧
      Bin regFirst ∧ Bin regLength ∧ Bin regNewLoad := by
  have a2 := polyAfterFrame.comp polyAfterFrame
  have a3 := a2.comp polyAfterFrame
  have hr : Bin (numericField 1) := Bin.read (polyAfterFrame.comp polyFirstFrame)
  have hw : Bin (numericField 2) := Bin.read (a2.comp polyFirstFrame)
  have hc : Bin (numericField 3) := Bin.read (a3.comp polyFirstFrame)
  have ha : Bin regFirst := Bin.read (polyFirstFrame.comp polyFirstFrame)
  have hsum := hw.add hc
  have hp : Bin regLength := by
    simpa only [Bin, regLength, two_mul] using (hsum.add hsum).add (Bin.constant 1)
  exact ⟨hr, hw, hc, a3.comp polyAfterFrame, ha, hp, by
    simpa only [Bin, regNewLoad, two_mul] using (hw.add (hp.add hp)).add ha⟩

private def prependRow (a b c : ℕ) (tail : Bits) : Bits :=
  delimit (encodedRow a b c) ++ tail

private theorem polyPrependRow {a b c : Bits → ℕ} {tail : Bits → Bits}
    (ha : Bin a) (hb : Bin b) (hc : Bin c) (ht : IsPolyTime tail) :
    IsPolyTime (fun z => prependRow (a z) (b z) (c z) (tail z)) :=
  polyPack (polyRow ha hb hc) ht

private def updateRegisters (z : Bits) : Bits :=
  let scale := numericField 1 z + 1
  let long := regLength z + regFirst z
  let jobs := prependRow 0 0 (scale * long) (prependRow 0 0 (scale * regLength z) (regRows z))
  if (firstFrame z).isEmpty then z else
    packState (afterFrame (firstFrame z)) (numericField 1 z) (regNewLoad z)
      (numericField 3 z + regNewLoad z) jobs

private theorem polyUpdate : IsPolyTime updateRegisters := by
  obtain ⟨hr, _, hc, hj, ha, hp, hw⟩ := polyRegs
  let h0 := Bin.constant 0
  have hs := hr.add (Bin.constant 1)
  unfold updateRegisters packState
  simpa only [List.append_assoc, Function.comp_apply, id_eq] using
    polyIte (polyFirstFrame.comp polyIsEmpty)
      (show IsPolyTime (id : Bits → Bits) from ⟨Turing.idComputableInPolyTime _⟩)
      (polyPack (polyFirstFrame.comp polyAfterFrame) (polyPack hr (polyPack hw
        (polyPack (hc.add hw) (polyPrependRow h0 h0 (hs.mul (hp.add ha))
          (polyPrependRow h0 h0 (hs.mul hp) hj))))))

private def packShop (jobs : Bits) (bound : ℕ) : Bits :=
  delimit (delimit (encodeNat 3) ++ (delimit jobs ++ encodeNat bound)) ++
    bitEncode ([[0], [1], [0, 1]] : List (List ℕ))

private def emit (z : Bits) : Bits :=
  let budget := (numericField 1 z + 1) * (numericField 3 z + numericField 2 z) + numericField 1 z
  let duration := budget + 1
  packShop (prependRow duration 0 duration (prependRow 0 duration duration (regRows z)))
    (4 * duration + budget)

private theorem polyEmit : IsPolyTime emit := by
  obtain ⟨slackTime, loadTime, costTime, rowsTime, _⟩ := polyRegs
  have budget := ((slackTime.add (Bin.constant 1)).mul (costTime.add loadTime)).add slackTime
  have duration := budget.add (Bin.constant 1)
  have jobs := polyPrependRow duration (Bin.constant 0) duration
    (polyPrependRow (Bin.constant 0) duration duration rowsTime)
  exact polyPack (polyPack (Bin.constant 3)
    (polyPack jobs (((Bin.constant 4).mul duration).add budget))) (polyConst _)

private theorem first_register (x : Bits) (r : ℕ) (b : JobPairData) :
    firstFrame (register x r b) = x := by simp [register, packState]

private theorem update_register (p x : Bits) (r : ℕ) (b : JobPairData) :
    updateRegisters (register (delimit p ++ x) r b) =
      register x r (addPair (decodeNat p) b) := by
  have hn : (delimit p ++ x).isEmpty = false := by cases p <;> rfl
  simp [updateRegisters, prependRow, register, packState, numericField, regRows, regFirst,
    regLength, regNewLoad, hn, addPair, nextLength, rows, encodedRow_eq, bitEncode_cons]

private theorem emit_register (r : ℕ) (b : JobPairData) :
    emit (register [] r b) =
      bitEncode (shop b.weights (r + 1) ((r + 1) * (b.cost + b.load) + r + 1)
        (4 * ((r + 1) * (b.cost + b.load) + r + 1) + ((r + 1) * (b.cost + b.load) + r))) := by
  simp only [emit, packShop, prependRow, register, packState, numericField, regRows,
    firstFrame_delimit, afterFrame_delimit, decode_encodeNat, encodedRow_eq]
  have hpair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (x : α) (y : β) :
      bitEncode (x, y) = delimit (bitEncode x) ++ bitEncode y := rfl
  unfold shop rows
  simp only [hpair, BinaryNatEncoding.bitEncode_nat, bitEncode_cons]

-- After processing m input bits, the numerical cost can be large but its binary
-- representation has at most 6 * m bits. It bounds each individual job length too.
private def Fit (m : ℕ) (b : JobPairData) : Prop :=
  b.cost.size ≤ 6 * m ∧ b.load ≤ b.cost ∧ b.weights.length ≤ 2 * m ∧
    ∀ p ∈ b.weights, p ≤ b.cost

private theorem fit_add (m : ℕ) (b : JobPairData) (hb : Fit m b) (p : Bits) :
    Fit (m + (delimit p).length) (addPair (decodeNat p) b) := by
  obtain ⟨hc, hw, hn, hj⟩ := hb
  let k := 6 * m + p.length + 1
  have ha : (decodeNat p).size ≤ p.length + 1 := by
    simpa only [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat] using Cslib.Complexity.FramedCNF.length_normalizeNat_le p
  have hc' := Nat.size_le.mp (show b.cost.size ≤ k by unfold k; omega)
  have hw' : b.load < 2 ^ k := by omega
  have ha' := Nat.size_le.mp (show (decodeNat p).size ≤ k by unfold k; omega)
  have hs : (b.cost + (b.load + 2 * nextLength b + decodeNat p)).size ≤ k + 5 := by
    apply Nat.size_le.mpr
    rw [pow_add]
    unfold nextLength
    omega
  refine ⟨hs.trans (by simp only [k, length_delimit]; omega), ?_, ?_, ?_⟩
  · change b.load + 2 * nextLength b + decodeNat p ≤
      b.cost + (b.load + 2 * nextLength b + decodeNat p)
    omega
  · change b.weights.length + 2 ≤ 2 * (m + (delimit p).length)
    rw [length_delimit]
    omega
  · intro q hq
    change q ∈ (nextLength b + decodeNat p) :: nextLength b :: b.weights at hq
    change q ≤ b.cost + (b.load + 2 * nextLength b + decodeNat p)
    simp only [List.mem_cons] at hq
    rcases hq with rfl | rfl | hq
    · omega
    · omega
    · have := hj q hq
      omega

private theorem register_bound (m : ℕ) (x : Bits) (r : ℕ) (b : JobPairData)
    (h : Fit m b) :
    (delimit (register x r b)).length ≤ 256 * (m + x.length + 1) * (m + x.length + r + 1) := by
  obtain ⟨hc, hw, hn, hj⟩ := h
  have hr : r.size ≤ r := Nat.size_le.mpr Nat.lt_two_pow_self
  have hd : (r + 1).size ≤ r + 1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have hrow : ∀ q ∈ rows r b, (bitEncode q).length ≤ 2 * (r + 1 + 6 * m) + 3 := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    have hp' : p.size ≤ 6 * m := (Nat.size_le_size (hj p hp)).trans hc
    have hprod : ((r + 1) * p).size ≤ r + 1 + 6 * m := by
      apply Nat.size_le.mpr
      rw [pow_add]
      have h₁ := Nat.size_le.mp hd
      have h₂ := Nat.size_le.mp hp'
      exact Nat.mul_lt_mul_of_lt_of_le h₁ h₂.le (by omega)
    simp only [bitEncode_cons, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode, Nat.size_zero]
    change 1 + (1 + (2 * ((r + 1) * p).size + 1 + 0)) ≤ _
    omega
  have hrows : (bitEncode (rows r b)).length ≤
      (rows r b).length * (4 * (r + 1 + 6 * m) + 7) := by
    generalize rows r b = ys at hrow ⊢
    induction ys with
    | nil => rw [List.length_nil, zero_mul]; exact le_rfl
    | cons y ys ih =>
      have hy := hrow y (by simp)
      have ht := ih (fun p hp => hrow p (by simp [hp]))
      simp only [bitEncode_cons, List.length_append, List.length_cons, length_delimit, Nat.add_mul]
      omega
  simp only [rows, List.length_map] at hrows
  have hh := Nat.mul_le_mul_right (4 * (r + 1 + 6 * m) + 7) hn
  have hl := (Nat.size_le_size hw).trans hc
  simp only [register, packState, length_delimit, List.length_append,
    BinaryNatEncoding.length_encodeNat]
  have hbound := hrows.trans hh
  change (bitEncode (rows r b)).length ≤ 2 * m * (4 * (r + 1 + 6 * m) + 7) at hbound
  ring_nf at hbound ⊢
  omega

-- Keeping just the original number of bits gives a length-preserving step.
-- The register bound ensures that this prefix contains the entire updated frame.
private def workspaceStep (z : Bits) : Bits :=
  (delimit (updateRegisters (firstFrame z)) ++ z).take z.length

private theorem polyWorkspaceStep : IsPolyTime workspaceStep := by
  have hz : IsPolyTime (fun z : Bits => List.replicate z.length false) := by
    simpa using polySize Polynomial.X
  have hid : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime _⟩
  have clip := (polyPair hz (polyPack (polyFirstFrame.comp polyUpdate) hid)).comp
    ZipXor.isPolyTime_zipWith_xor
  convert clip using 1
  funext z
  apply List.ext_getElem
  · simp [workspaceStep, Function.comp_apply]
  · intro i hi hi'
    simp [workspaceStep, Function.comp_apply, List.getElem_zipWith]

private theorem workspaceStep_length (z : Bits) : (workspaceStep z).length = z.length := by
  simp [workspaceStep]

private theorem workspaceStep_frame (z : Bits)
    (h : (delimit (updateRegisters (firstFrame z))).length ≤ z.length) :
    firstFrame (workspaceStep z) = updateRegisters (firstFrame z) := by
  rw [workspaceStep, List.take_append, List.take_of_length_le h, firstFrame_delimit]

private theorem runWorkspace (k : ℕ) (ps : List Bits) (q : List ℕ) (m r : ℕ) (z : Bits)
    (hk : ps.length ≤ k) (hb : Fit m (pairs q))
    (hz : firstFrame z = register (ps.map delimit).flatten r (pairs q))
    (hw : 256 * (m + (ps.map delimit).flatten.length + 1) *
      (m + (ps.map delimit).flatten.length + r + 1) ≤ z.length) :
    firstFrame (workspaceStep^[k] z) = register [] r (pairs ((ps.map decodeNat).reverse ++ q)) := by
  induction k generalizing ps q m z with
  | zero =>
    have he : ps = [] := List.eq_nil_of_length_eq_zero (by omega)
    simpa [he] using hz
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases ps with
    | nil =>
      have he : updateRegisters (firstFrame z) = register [] r (pairs q) := by
        simp [hz, updateRegisters, first_register]
      have hf : firstFrame (workspaceStep z) = register [] r (pairs q) := by
        rw [workspaceStep_frame, he]
        rw [he]
        exact (register_bound m [] r _ hb).trans hw
      simpa using ih [] q m (workspaceStep z) (by simp) hb hf
        (by simpa [workspaceStep_length] using hw)
    | cons p ps =>
      let n := m + (delimit p).length
      let bs := (ps.map delimit).flatten
      have he : updateRegisters (firstFrame z) = register bs r (pairs (decodeNat p :: q)) := by
        rw [hz, List.map_cons, List.flatten_cons, update_register, pairs]
      have hb' : Fit n (pairs (decodeNat p :: q)) := fit_add m _ hb p
      have hw' : 256 * (n + bs.length + 1) * (n + bs.length + r + 1) ≤ z.length := by
        simpa only [bs, n, List.map_cons, List.flatten_cons, List.length_append, Nat.add_assoc]
          using hw
      have hf : firstFrame (workspaceStep z) = register bs r (pairs (decodeNat p :: q)) := by
        rw [workspaceStep_frame, he]
        rw [he]
        exact (register_bound n bs r _ hb').trans hw'
      rw [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ih ps (decodeNat p :: q) n (workspaceStep z) (by simpa using hk) hb' hf
        (by simpa only [workspaceStep_length] using hw')

private def initialWorkspace (x : Bits) : Bits :=
  delimit (register x (slack x) (pairs [])) ++ List.replicate (4096 * (x.length + 1) ^ 3) false

private theorem polyInitialWorkspace : IsPolyTime initialWorkspace := by
  have hpad : IsPolyTime (fun x : Bits => List.replicate (4096 * (x.length + 1) ^ 3) false) := by
    have he (n : ℕ) :
        Polynomial.eval n (Polynomial.C 4096 * (Polynomial.X + 1) ^ 3) = 4096 * (n + 1) ^ 3 := by
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one]
    convert polySize (Polynomial.C 4096 * (Polynomial.X + 1) ^ 3) using 2 with x
    exact congrArg (fun k => List.replicate k false) (he x.length).symm
  unfold initialWorkspace register packState
  simpa only [List.append_assoc, id_eq, pairs, rows, List.map_nil] using!
    polyPack (polyPack (show IsPolyTime (id : Bits → Bits) from
      ⟨Turing.idComputableInPolyTime _⟩) (polyPack polySlack (polyConst [false, false]))) hpad

private def reduction (x : Bits) : Bits :=
  match bitDecode (α := List ℕ) x with
  | none => []
  | some _ => emit <| firstFrame <|
      (workspaceStep^[(bitEncode (initialWorkspace x)).length + 1]) (initialWorkspace x)

private theorem polyReduction : IsPolyTime reduction := by
  have hi := IsPolyTime.iterate polyWorkspaceStep 0 (fun z => by
    simp [length_bitEncode_bits, workspaceStep_length])
  have hr := ((polyInitialWorkspace.comp hi).comp polyFirstFrame).comp polyEmit
  have guard := polyDecodable_list polyDecodable_nat id ⟨Turing.idComputableInPolyTime _⟩
  convert polyIte guard hr (polyConst []) using 1
  funext x
  cases h : bitDecode (α := List ℕ) x <;> simp [reduction, h, Function.comp_def]

private theorem pairCount (xs : List ℕ) : (pairs xs).weights.length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [pairs, addPair, List.length_cons]; omega

private theorem reduction_correct (x : Bits) :
    partitionDec x = mpmFlowShopTwoMachinesMeanFlowTimeDec (reduction x) := by
  classical
  cases h : bitDecode (α := List ℕ) x with
  | none =>
    simp only [partitionDec, reduction, h]
    rfl
  | some xs =>
    have hlen := decoded_list_length_le h
    rw [decode_list_nat] at h
    obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    have hx := blocks_decode_sound hp
    let z := initialWorkspace x
    let r := slack x
    let ys := (ps.map decodeNat).reverse
    have hr : ((pairs ys).weights.length + 2) ^ 2 + 2 ≤ r := by
      rw [pairCount]
      unfold ys r slack
      simp only [List.length_reverse]
      exact Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) _) _
    have hpad : 4096 * (x.length + 1) ^ 3 ≤ z.length := by simp [z, initialWorkspace]
    have hspace : 256 * (0 + (ps.map delimit).flatten.length + 1) *
        (0 + (ps.map delimit).flatten.length + r + 1) ≤ z.length := by
      rw [← hx]
      apply le_trans _ hpad
      unfold r slack
      ring_nf
      omega
    have hz : firstFrame z = register (ps.map delimit).flatten r (pairs []) := by
      simp only [z, initialWorkspace, firstFrame_delimit, r, ← hx]
    have hk : ps.length ≤ (bitEncode z).length + 1 := by
      rw [length_bitEncode_bits]
      have hraw := blocks_length_le hp
      have hle : x.length ≤ z.length := by
        simp only [z, initialWorkspace, register, packState, List.length_append, length_delimit]
        omega
      omega
    have hh := runWorkspace _ ps [] 0 r z hk (by simp [Fit, pairs]) hz hspace
    have hd : bitDecode (α := List ℕ) x = some (ps.map decodeNat) := by
      simp [decode_list_nat, hp]
    simp only [reduction, hd, partitionDec]
    change decide (PartitionFeasible _) = mpmFlowShopTwoMachinesMeanFlowTimeDec
      (emit (firstFrame (workspaceStep^[(bitEncode z).length + 1] z)))
    rw [hh, List.append_nil, emit_register, mpmFlowShopTwoMachinesMeanFlowTimeDec,
      bitDecode_bitEncode]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, shop_feasible]
    have he : PartitionFeasible (ps.map decodeNat) ↔ PartitionFeasible ys := by
      constructor <;> rintro ⟨l, hl, hs⟩
      · exact ⟨l.reverse, hl.reverse, by simpa [ys] using hs⟩
      · exact ⟨l.reverse, by simpa [ys] using hl.reverse, by simpa [ys] using hs⟩
    refine he.trans ⟨fun hpart => ⟨shop_wellFormed _ _ _ _ ?_,
      shop_forward ys (r + 1) r (by omega) hr hpart⟩,
      fun hs => shop_backward ys (r + 1) r (by omega) hs.2⟩
    omega

/-- **SAT reduces to MULTI-PURPOSE MACHINE FLOW SHOP WITH TWO MACHINES TO MINIMIZE TOTAL
COMPLETION TIME (`FMPM2||∑ Cᵢ`).** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Garey, Johnson and Sethi (1976) (abstract; $F2||\sum C_i$,
the special case $\mu_j = \{M_j\}$). -/
public theorem satDec_polyManyOneRed_mpmFlowShopTwoMachinesMeanFlowTime :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec mpmFlowShopTwoMachinesMeanFlowTimeDec
    := by
  exact Cslib.Complexity.PolyManyOneRed.trans
    (partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    ⟨reduction, polyReduction, reduction_correct⟩

end MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesMeanFlowTime
