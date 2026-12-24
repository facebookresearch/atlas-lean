/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.UnconstrainedTravelingTournamentDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedHardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# SAT reduces to the unconstrained traveling tournament problem

Give each vertex of an undirected graph a team and put many more teams at one hub. A hub
team must visit each vertex once. The cheapest possible tour visits the vertices along a
Hamiltonian path without returning to the hub in between. A circle schedule realizes this
cost for all but a few hub teams, and the number of hub teams absorbs the remaining costs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnconstrainedTravelingTournament

open Finset BitstringEncoding
open HamiltonianPathUndirected
  (HamiltonianPathUndirectedFeasible Graph hamiltonianPathUndirectedDec)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

private abbrev Input := HamiltonianPathUndirected.HamiltonianPathUndirectedInstance

private def dist (i : Input) (a b : ℕ) : ℕ :=
  if a < i.1 then
    if b < i.1 then
      if a = b then 0 else if (a, b) ∈ i.2 ∨ (b, a) ∈ i.2 then 1 else 2
    else 1
  else if b < i.1 then 1 else 0

variable {i : Input} {m t a b : ℕ}

private theorem dist_le (i : Input) (a b : ℕ) : dist i a b ≤ 2 := by
  unfold dist
  split_ifs <;> decide

private theorem dist_symm (i : Input) (a b : ℕ) : dist i a b = dist i b a := by
  by_cases ha : a < i.1 <;> by_cases hb : b < i.1 <;> simp [dist, ha, hb, eq_comm, or_comm]

private theorem dist_triangle (i : Input) (a b c : ℕ) :
    dist i a c ≤ dist i a b + dist i b c := by
  by_cases hab : a = b
  · subst b; omega
  by_cases hbc : b = c
  · subst c; omega
  by_cases ha : a < i.1 <;> by_cases hb : b < i.1 <;> by_cases hc : c < i.1 <;>
    simp only [dist, ha, hb, hc, hab, hbc, ↓reduceIte] <;> (try split_ifs) <;> decide

private theorem dist_one (a b : Fin i.1) : dist i a b = 1 ↔ (Graph i).Adj a b := by
  simp [dist, a.isLt, b.isLt, Graph, Cslib.Complexity.Karp.edgeGraph,
    SimpleGraph.fromRel_adj, ← Fin.val_inj, ite_eq_iff]
  tauto

/-! ### A hub team's itinerary -/

private abbrev Opp := ℕ → ℕ → ℕ
private abbrev Home := ℕ → ℕ → Bool

-- Pad each end of the schedule with the team's own venue.
private def stop (m : ℕ) (o : Opp) (h : Home) (t r : ℕ) : ℕ :=
  if r = 0 ∨ 2 * m < r then t else venue o h t (r - 1)

private def cost (i : Input) (m : ℕ) (x : ℕ → ℕ) : ℕ :=
  ∑ r ∈ range (2 * m + 1), dist i (x r) (x (r + 1))

variable {o : Opp} {h : Home} {x : ℕ → ℕ}

private theorem stop_game {r : ℕ} (hr : r < 2 * m) :
    stop m o h t (r + 1) = venue o h t r := by
  simp [stop, show ¬2 * m < r + 1 by omega]

private theorem travel_eq (hm : 0 < m) (i : Input) (o : Opp) (h : Home) :
    totalTravel (dist i) (m + 1) o h =
      ∑ t ∈ range (m + 1), cost i m (stop m o h t) := by
  refine sum_congr rfl fun t _ => ?_
  simp only [numRounds, Nat.add_sub_cancel, cost, sum_range_succ]
  have last : stop m o h t (2 * m) = venue o h t (2 * m - 1) := by
    simp [stop, show 2 * m ≠ 0 by omega]
  have endpt : stop m o h t (2 * m + 1) = t := by simp [stop]
  rw [last, endpt, ← Nat.sub_add_cancel (show 1 ≤ 2 * m by omega), sum_range_succ']
  simp only [Nat.sub_add_cancel (show 1 ≤ 2 * m by omega), add_comm (dist i t _)]
  congr 2
  · refine sum_congr rfl fun r hr => ?_
    rw [mem_range] at hr
    rw [stop_game (by omega), stop_game (by omega)]
  · simp [stop, hm.ne']

-- Each vertex is the venue of exactly one game of a hub team: its away game there.
private def Visits (n m : ℕ) (x : ℕ → ℕ) : Prop :=
  n ≤ x 0 ∧ n ≤ x (2 * m + 1) ∧ ∀ a < n, ∃! r, r < 2 * m + 1 ∧ x r = a

private theorem visits {n : ℕ} (hs : IsDoubleRoundRobin (m + 1) o h)
    (ht : n ≤ t) (ht' : t < m + 1) : Visits n m (stop m o h t) := by
  refine ⟨by simpa [stop], by simpa [stop], fun a ha => ?_⟩
  have hg := hs.2 a (by omega) t ht' (by omega)
  rw [card_eq_one_iff_existsUnique] at hg
  simp only [mem_filter, mem_range, numRounds, Nat.add_sub_cancel] at hg
  obtain ⟨r, ⟨hr, ho, hh⟩, hu⟩ := hg
  have game := hs.1 a (by omega) r hr
  rw [ho, hh] at game
  refine ⟨r + 1, ⟨by omega, ?_⟩, ?_⟩
  · rw [stop_game hr, venue, game.2.2.2, game.2.2.1]; rfl
  · rintro (_ | s) ⟨hs', he⟩
    · simp [stop, show t ≠ a by omega] at he
    have hsm : s < 2 * m := by omega
    rw [stop_game hsm, venue] at he
    split at he
    · omega
    next hn =>
      have g := hs.1 t ht' s hsm
      rw [he, Bool.eq_false_iff.mpr hn] at g
      exact congrArg Nat.succ (hu s ⟨hsm, g.2.2.1, g.2.2.2⟩)

private def stops (n m : ℕ) (x : ℕ → ℕ) := (range (2 * m + 1)).filter fun r => x r < n

private theorem stops_inj {n : ℕ} (hv : Visits n m x) : Set.InjOn x (stops n m x) := by
  intro r hr s hs he
  obtain ⟨hr, ha⟩ := mem_filter.mp hr
  exact (hv.2.2 _ ha).unique ⟨mem_range.mp hr, rfl⟩ ⟨mem_range.mp (mem_filter.mp hs).1, he.symm⟩

private theorem stops_card {n : ℕ} (hv : Visits n m x) : (stops n m x).card = n := by
  refine (card_bij (t := range n) (fun r _ => x r) (fun r hr => mem_range.mpr
    (mem_filter.mp hr).2) (fun _ hr _ hs => stops_inj hv hr hs) ?_).trans (card_range _)
  intro a ha
  obtain ⟨r, ⟨hr, he⟩, -⟩ := hv.2.2 a (mem_range.mp ha)
  exact ⟨r, mem_filter.mpr ⟨mem_range.mpr hr, he.symm ▸ mem_range.mp ha⟩, he⟩

private theorem rough (hv : Visits i.1 m x) : cost i m x ≤ 2 * i.1 := by
  let f (r : ℕ) := if x r < i.1 then 1 else 0
  have hsum : ∑ r ∈ range (2 * m + 1), f r = i.1 := by
    unfold f
    rw [sum_boole]; exact stops_card hv
  have shift : ∑ r ∈ range (2 * m + 1), f (r + 1) = i.1 := by
    have he := sum_range_succ' f (2 * m + 1)
    rw [sum_range_succ, hsum, show f 0 = 0 by simp [f, hv.1.not_gt],
      show f (2 * m + 1) = 0 by simp [f, hv.2.1.not_gt]] at he
    simpa using he.symm
  calc
    _ ≤ ∑ r ∈ range (2 * m + 1), (f r + f (r + 1)) := by
      apply sum_le_sum
      intro r _
      unfold f dist
      split_ifs <;> decide
    _ = _ := by rw [sum_add_distrib, hsum, shift, two_mul]

-- At cost at most n + 1 the only travel not charged to leaving a vertex is the first
-- trip out of the hub. Thus there is a single block of vertices, joined by unit edges.
private theorem path_of_cheap (hn : 0 < i.1) (hv : Visits i.1 m x)
    (hc : cost i m x ≤ i.1 + 1) : HamiltonianPathUndirectedFeasible i := by
  let s := stops i.1 m x
  have hcard : s.card = i.1 := stops_card hv
  have ne : s.Nonempty := card_pos.mp (by omega)
  let k := s.min' ne
  let l := s.max' ne
  have hk : k ∈ s := min'_mem _ _
  have hl : l ∈ s := max'_mem _ _
  have mem {r : ℕ} : r ∈ s ↔ r < 2 * m + 1 ∧ x r < i.1 := by simp [s, stops]
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun he =>
    hv.1.not_gt (he ▸ (mem.mp hk).2)
  have hprev : i.1 ≤ x (k - 1) := by
    by_contra! ha
    have hmin : k ≤ k - 1 := min'_le _ _ (mem.mpr ⟨by have := (mem.mp hk).1; omega, ha⟩)
    omega
  let charge (r : ℕ) := (if x r < i.1 then 1 else 0) + (if r = k - 1 then 1 else 0)
  have total : ∑ r ∈ range (2 * m + 1), charge r = i.1 + 1 := by
    have hkm : k - 1 ∈ range (2 * m + 1) := mem_range.mpr (by have := (mem.mp hk).1; omega)
    unfold charge
    rw [sum_add_distrib, sum_boole, sum_ite_eq', ite_eq_left hkm]
    exact congrArg (· + 1) hcard
  have bound (r) (hr : r ∈ range (2 * m + 1)) : charge r ≤ dist i (x r) (x (r + 1)) := by
    by_cases he : r = k - 1
    · subst r
      simp [charge, dist, hprev.not_gt, Nat.sub_add_cancel hk0, (mem.mp hk).2]
    by_cases hx : x r < i.1
    · have hne : x r ≠ x (r + 1) := by
        intro heq
        have hx' : x (r + 1) < i.1 := heq ▸ hx
        have hr' : r + 1 < 2 * m + 1 := by
          have := mem_range.mp hr
          exact lt_of_le_of_ne (by omega) fun h => hv.2.1.not_gt (h ▸ hx')
        have := stops_inj hv (mem.mpr ⟨mem_range.mp hr, hx⟩) (mem.mpr ⟨hr', hx'⟩) heq
        omega
      simp only [charge, he, hx, dist, hne, ↓reduceIte]
      split_ifs <;> decide
    · simp [charge, he, hx]
  have tight := (sum_eq_sum_iff_of_le bound).mp
    ((sum_le_sum bound).antisymm (hc.trans_eq total.symm))
  have chain (r : ℕ) (hr : k ≤ r) (hr' : r ≤ l) : r ∈ s := by
    induction hr' using Nat.decreasingInduction with
    | self => exact hl
    | of_succ r hrl ih =>
      have hs := mem.mp (ih (by omega))
      refine mem.mpr ⟨by omega, ?_⟩
      by_contra hx
      have := tight r (mem_range.mpr (by omega))
      simp [charge, hx, dist, hs.2, show r ≠ k - 1 by omega] at this
  have sub : s ⊆ Ico k (l + 1) := fun r hr =>
    mem_Ico.mpr ⟨min'_le _ _ hr, Nat.lt_succ_of_le (le_max' _ _ hr)⟩
  have size := card_le_card sub
  rw [hcard, Nat.card_Ico] at size
  have pos (j : Fin i.1) : k + j.val ∈ s := chain _ (by omega) (by omega)
  let p (j : Fin i.1) : Fin i.1 := ⟨x (k + j.val), (mem.mp (pos j)).2⟩
  have inj : Function.Injective p := by
    intro a b he
    exact Fin.ext (Nat.add_left_cancel (stops_inj hv (pos a) (pos b) (congrArg Fin.val he)))
  refine ⟨List.ofFn p, List.nodup_ofFn.mpr inj, List.length_ofFn, fun v =>
    List.mem_ofFn.mpr (Finite.surjective_of_injective inj v), ?_⟩
  intro j hj
  rw [List.getElem_ofFn, List.getElem_ofFn, ← dist_one]
  simp only [List.length_ofFn] at hj
  have hx := mem.mp (pos ⟨j, by omega⟩)
  have he := tight (k + j) (mem_range.mpr hx.1)
  simp only [charge, ite_eq_left hx.2, ite_eq_right (show k + j ≠ k - 1 by omega), add_zero] at he
  exact he.symm

/-! ### The circle schedule -/

-- Apart from team m, label teams by positions on an odd ring. Two positions play in the
-- round given by their sum modulo m. The fixed point of the reflection plays team m.
private def slot (m a b : ℕ) : ℕ :=
  let s := if a = m then b + b else if b = m then a + a else a + b
  if s < m then s else s - m

private theorem slot_lt (ha : a < m + 1) (hb : b < m + 1) (hne : a ≠ b) :
    slot m a b < m := by
  unfold slot
  dsimp only
  split_ifs <;> omega

private theorem slot_inj {c : ℕ} (hm : Odd m) (ha : a < m + 1) (hb : b < m + 1)
    (hc : c < m + 1) (hab : a ≠ b) (hac : a ≠ c) (he : slot m a b = slot m a c) :
    b = c := by
  obtain ⟨k, hk⟩ := hm
  unfold slot at he
  dsimp only at he
  split_ifs at he <;> omega

private def leg (m r : ℕ) := if r < m then r else r - m

private structure Circle (m : ℕ) (p : ℕ → ℕ) (o : Opp) (h : Home) : Prop where
  games : IsDoubleRoundRobin (m + 1) o h
  pair : ∀ a < m + 1, ∀ b < m + 1, a ≠ b → ∀ r < 2 * m,
    o a r = b ↔ slot m (p a) (p b) = leg m r
  host : ∀ a r, h a r = decide (if r < m then a < o a r else o a r < a)

private theorem circle_exists (hm : Odd m) (p : ℕ → ℕ) (hp : ∀ a < m + 1, p a < m + 1)
    (hi : Function.Injective p) : ∃ o h, Circle m p o h := by
  let f (a b : ℕ) := slot m (p a) (p b)
  have symm (a b : ℕ) : f a b = f b a := by
    unfold f slot
    dsimp only
    split_ifs <;> omega
  have inj (a) (ha : a < m + 1) : Set.InjOn (f a) ((range (m + 1)).erase a) := by
    intro b hb c hc he
    simp only [mem_coe, mem_erase, mem_range] at hb hc
    exact hi (slot_inj hm (hp a ha) (hp b hb.2) (hp c hc.2)
      (hi.ne hb.1.symm) (hi.ne hc.1.symm) he)
  have exists_opp (a : ℕ) (ha : a < m + 1) (r : ℕ) (hr : r < 2 * m) :
      ∃ b ∈ (range (m + 1)).erase a, f a b = leg m r := by
    have maps : Set.MapsTo (f a) ((range (m + 1)).erase a) (range m) := by
      intro b hb
      simp only [mem_coe, mem_erase, mem_range] at hb
      exact mem_range.mpr (slot_lt (hp a ha) (hp b hb.2) (hi.ne hb.1.symm))
    exact surjOn_of_injOn_of_card_le _ maps (inj a ha)
      (by rw [card_erase_of_mem (mem_range.mpr ha), card_range, card_range]; omega)
      (mem_range.mpr (by unfold leg; split <;> omega))
  choose! o ho hf using exists_opp
  let h (a r : ℕ) := decide (if r < m then a < o a r else o a r < a)
  have pair (a) (ha : a < m + 1) (b) (hb : b < m + 1) (hab : a ≠ b) (r) (hr : r < 2 * m) :
      o a r = b ↔ f a b = leg m r := by
    refine ⟨fun he => he ▸ hf a ha r hr, fun he => ?_⟩
    exact inj a ha (ho a ha r hr) (mem_erase.mpr ⟨hab.symm, mem_range.mpr hb⟩)
      ((hf a ha r hr).trans he.symm)
  refine ⟨o, h, ⟨?_, ?_⟩, pair, fun _ _ => rfl⟩
  · intro a ha r hr
    obtain ⟨hne, hb⟩ := mem_erase.mp (ho a ha r hr)
    have he := (pair _ (mem_range.mp hb) a ha hne r hr).mpr ((symm _ _).trans (hf a ha r hr))
    refine ⟨mem_range.mp hb, hne, he, ?_⟩
    rw [Bool.eq_iff_iff]
    simp only [h, he, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    split <;> omega
  · intro a ha b hb hab
    rw [card_eq_one_iff_existsUnique]
    simp only [mem_filter, mem_range, numRounds, Nat.add_sub_cancel]
    have hf' : f a b < m := slot_lt (hp a ha) (hp b hb) (hi.ne hab)
    let q := if a < b then f a b else m + f a b
    have hq : q < 2 * m := by unfold q; split <;> omega
    have hoq := (pair a ha b hb hab q hq).mpr (by unfold leg q; split_ifs <;> omega)
    refine ⟨q, ⟨hq, hoq, ?_⟩, ?_⟩
    · simp only [h, hoq, decide_eq_true_eq]
      unfold q; split_ifs <;> omega
    · rintro r ⟨hr, he, ht⟩
      have he' := (pair a ha b hb hab r hr).mp he
      simp only [h, he, decide_eq_true_eq] at ht
      unfold leg at he'
      unfold q
      split_ifs at * <;> omega

-- The path order is used only in the schedule witnessing feasibility, not in the matrix.
private structure OrderOn (i : Input) (p : ℕ → ℕ) : Prop where
  inj : Function.Injective p
  vertex : ∀ a < i.1, p a < i.1
  hub : ∀ a, i.1 ≤ a → p a = a
  edge : ∀ a < i.1, ∀ b < i.1, p b = p a + 1 → dist i a b = 1

private theorem order_exists (hp : HamiltonianPathUndirectedFeasible i) : ∃ p, OrderOn i p := by
  obtain ⟨l, -, hl, hall, hadj⟩ := hp
  let p (a : ℕ) := if ha : a < i.1 then l.idxOf ⟨a, ha⟩ else a
  have lt (a) (ha : a < i.1) : p a < l.length := by
    simp only [p, dite_eq_left ha]
    exact List.idxOf_lt_length_iff.mpr (hall _)
  have val (a) (ha : a < i.1) : (l[p a]'(lt a ha)).val = a := by
    simp only [p, dite_eq_left ha, List.getElem_idxOf]
  have hub (a) (ha : i.1 ≤ a) : p a = a := by simp [p, ha.not_gt]
  refine ⟨p, ?_, fun a ha => (lt a ha).trans_eq hl, hub, ?_⟩
  · intro a b he
    by_cases ha : a < i.1
    · have hb : b < i.1 := by
        by_contra! hb
        have := hub b hb
        have := lt a ha
        omega
      simpa only [he, val b hb] using (val a ha).symm
    · rw [hub _ (by omega)] at he
      by_cases hb : b < i.1
      · have := lt b hb; omega
      rw [hub _ (by omega)] at he
      exact he
  · intro a ha b hb he
    have hg := hadj (p a) (by have := lt b hb; omega)
    rw [← dist_one] at hg
    simpa only [← he, val a ha, val b hb] using hg

variable {p : ℕ → ℕ}

-- A hub position whose visits do not wrap around the ring sees consecutive vertices
-- in path order. The only possible nonzero steps lie in [t, t + n].
private theorem regular (hp : OrderOn i p) (hs : Circle m p o h) (hn : 0 < i.1)
    (ht : i.1 ≤ t) (ht' : t + i.1 ≤ m) : cost i m (stop m o h t) ≤ i.1 + 1 := by
  let x := stop m o h t
  have whereAt (r : ℕ) (ha : x r < i.1) : r = t + p (x r) + 1 := by
    have hr : 0 < r ∧ r ≤ 2 * m := by
      by_contra hf
      have : x r = t := by simp [x, stop, show r = 0 ∨ 2 * m < r by omega]
      omega
    have hv : venue o h t (r - 1) = x r := by simp [x, stop, hr.1.ne', hr.2.not_gt]
    unfold venue at hv
    split at hv
    · omega
    next haway =>
      have he := (hs.pair t (by omega) (x r) (by omega) (by omega) (r - 1) (by omega)).mp hv
      have hx := hp.vertex _ ha
      rw [hs.host, hv] at haway
      rw [hp.hub t ht] at he
      simp only [decide_eq_true_eq] at haway
      unfold slot leg at he
      dsimp only at he
      split_ifs at he haway <;> omega
  calc
    _ ≤ ∑ r ∈ range (2 * m + 1), (if r ∈ Ico t (t + i.1 + 1) then 1 else 0) := by
      apply sum_le_sum
      intro r _
      change dist i (x r) (x (r + 1)) ≤ _
      by_cases ha : x r < i.1
      · have h₁ := whereAt r ha
        have := hp.vertex _ ha
        rw [ite_eq_left (mem_Ico.mpr ⟨by omega, by omega⟩)]
        by_cases hb : x (r + 1) < i.1
        · have h₂ := whereAt (r + 1) hb
          exact (hp.edge _ ha _ hb (by omega)).le
        simp [dist, ha, hb]
      · by_cases hb : x (r + 1) < i.1
        · have h₂ := whereAt (r + 1) hb
          have := hp.vertex _ hb
          rw [ite_eq_left (mem_Ico.mpr ⟨by omega, by omega⟩)]
          simp [dist, ha, hb]
        simp [dist, ha, hb]
    _ ≤ _ := by
      rw [sum_boole, Nat.cast_id]
      exact (card_le_card (show _ ⊆ Ico t (t + i.1 + 1) from fun _ hr =>
        (mem_filter.mp hr).2)).trans (by rw [Nat.card_Ico]; omega)

-- After the first 2n rounds of either leg, a vertex team plays only hub teams.
-- These games are all at home in the first leg and all at the hub in the second.
private theorem vertex_cost (hp : OrderOn i p) (hs : Circle m p o h) (hm : 2 * i.1 < m)
    (ht : t < i.1) : cost i m (stop m o h t) ≤ 8 * i.1 + 6 := by
  let x := stop m o h t
  let d (r : ℕ) := dist i (x r) (x (r + 1))
  have late (r : ℕ) (hr : r < 2 * m) (hl : 2 * i.1 ≤ leg m r) :
      (r < m → x (r + 1) = t) ∧ (m ≤ r → i.1 ≤ x (r + 1)) := by
    obtain ⟨ho, hne, -⟩ := hs.games.1 t (by omega) r hr
    have hb : i.1 ≤ o t r := by
      by_contra! hb
      have he := (hs.pair t (by omega) _ ho hne.symm r hr).mp rfl
      have := hp.vertex _ ht
      have := hp.vertex _ hb
      unfold slot at he
      dsimp only at he
      split_ifs at he <;> omega
    have hto : t < o t r := by omega
    change (r < m → stop m o h t (r + 1) = _) ∧ (m ≤ r → i.1 ≤ stop m o h t (r + 1))
    rw [stop_game hr, venue, hs.host]
    constructor
    · intro hlt; simp [hlt, hto]
    · intro hle; simp [hle.not_gt, hto.asymm, hb]
  have block (s : ℕ) (hz : ∀ r, 2 * i.1 < r → r < m → d (s + r) = 0) :
      ∑ r ∈ range m, d (s + r) ≤ 4 * i.1 + 2 := by
    rw [← Nat.add_sub_of_le (show 2 * i.1 + 1 ≤ m by omega), sum_range_add]
    rw [sum_eq_zero (s := range (m - (2 * i.1 + 1))) (by
      intro j hj
      rw [mem_range] at hj
      exact hz _ (by omega) (by omega)), add_zero]
    exact (sum_le_card_nsmul _ _ 2 (fun _ _ => dist_le _ _ _)).trans (by
      rw [card_range, smul_eq_mul]; omega)
  have h₁ := block 0 fun r hr hrm => by
    have hprev := (late (r - 1) (by omega) (by unfold leg; split <;> omega)).1 (by omega)
    have hnow := (late r (by omega) (by unfold leg; split <;> omega)).1 hrm
    rw [Nat.sub_add_cancel (by omega)] at hprev
    simp [d, hprev, hnow, dist, ht]
  simp only [zero_add] at h₁
  have h₂ := block m fun r hr hrm => by
    have hprev := (late (m + r - 1) (by omega) (by unfold leg; split <;> omega)).2 (by omega)
    have hnow := (late (m + r) (by omega) (by unfold leg; split <;> omega)).2 (by omega)
    rw [Nat.sub_add_cancel (by omega)] at hprev
    simp [d, dist, hprev.not_gt, hnow.not_gt]
  have h₃ : d (2 * m) ≤ 2 := dist_le _ _ _
  change ∑ r ∈ range (2 * m + 1), d r ≤ _
  rw [sum_range_succ, two_mul, sum_range_add]
  rw [two_mul] at h₃
  omega

-- Allow n + 1 per team and a quadratic surplus for the n vertex teams and the last n
-- hub teams. Without a path, each of the m + 1 - n hub teams alone needs at least n + 2.
private def budget (n m : ℕ) := (m + 1) * (n + 1) + 12 * (n + 1) * (n + 1)

private theorem schedule_of_path (hn : 0 < i.1) (hm : 2 * i.1 < m) (hodd : Odd m)
    (hpath : HamiltonianPathUndirectedFeasible i) :
    ∃ o h, IsDoubleRoundRobin (m + 1) o h ∧ totalTravel (dist i) (m + 1) o h ≤ budget i.1 m := by
  obtain ⟨p, hp⟩ := order_exists hpath
  have bound (a) (ha : a < m + 1) : p a < m + 1 := by
    by_cases hv : a < i.1
    · exact (hp.vertex _ hv).trans (by omega)
    rwa [hp.hub _ (by omega)]
  obtain ⟨o, h, hs⟩ := circle_exists hodd p bound hp.inj
  refine ⟨o, h, hs.games, ?_⟩
  rw [travel_eq (by omega)]
  let f (t : ℕ) := cost i m (stop m o h t)
  let k := m + 1 - 2 * i.1
  have he : m + 1 = i.1 + k + i.1 := by unfold k; omega
  have vertices := sum_le_card_nsmul (range i.1) f (8 * i.1 + 6) fun _ ht =>
    vertex_cost hp hs hm (mem_range.mp ht)
  have hubs := sum_le_card_nsmul (range k) (fun r => f (i.1 + r)) (i.1 + 1) fun r hr =>
    regular hp hs hn (by omega) (by rw [mem_range] at hr; omega)
  have rest := sum_le_card_nsmul (range i.1) (fun r => f (i.1 + k + r)) (2 * i.1) fun r hr =>
    rough (visits hs.games (by omega) (by rw [mem_range] at hr; omega))
  simp only [card_range, smul_eq_mul] at vertices hubs rest
  change ∑ r ∈ range (m + 1), f r ≤ _
  rw [he, sum_range_add, sum_range_add]
  refine (add_le_add (add_le_add vertices hubs) rest).trans ?_
  unfold budget
  rw [he]
  nlinarith

private theorem path_of_schedule (hn : 0 < i.1) (hm : 20 * (i.1 + 1) * (i.1 + 1) < m)
    (hs : IsDoubleRoundRobin (m + 1) o h) (hc : totalTravel (dist i) (m + 1) o h ≤ budget i.1 m) :
    HamiltonianPathUndirectedFeasible i := by
  have hm' : i.1 < m := by nlinarith
  rw [travel_eq (by omega)] at hc
  by_contra hno
  let k := m + 1 - i.1
  have he : m + 1 = i.1 + k := by unfold k; omega
  have lower : ∑ _r ∈ range k, (i.1 + 2) ≤
      ∑ r ∈ range k, cost i m (stop m o h (i.1 + r)) := by
    refine sum_le_sum fun r hr => ?_
    rw [mem_range] at hr
    exact Nat.lt_of_not_ge fun hle => hno (path_of_cheap hn
      (visits hs (by omega) (by omega)) hle)
  rw [sum_const, card_range, smul_eq_mul] at lower
  rw [he, sum_range_add] at hc
  have hle := lower.trans ((Nat.le_add_left _ _).trans hc)
  unfold budget at hle
  rw [he] at hle
  nlinarith

/-! ### The reduction on decoded instances -/

-- Every vertex except the first occurs as an endpoint of a path edge. This lets us
-- bound the size of the matrix in terms of the explicit list, not the binary vertex count.
private theorem small (hn : 0 < i.1) (hp : HamiltonianPathUndirectedFeasible i) :
    i.1 < 2 * (i.2.length + 1) := by
  obtain ⟨l, -, hl, hall, hadj⟩ := hp
  let ends := i.2.map Prod.fst ++ i.2.map Prod.snd
  let first := (l[0]'(by omega)).val
  have sub : range i.1 ⊆ (first :: ends).toFinset := by
    intro a ha
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp (hall ⟨a, mem_range.mp ha⟩)
    rw [List.mem_toFinset, List.mem_cons]
    cases j with
    | zero => exact .inl (congrArg Fin.val he).symm
    | succ j =>
      right
      have hg := hadj j hj
      rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, he] at hg
      rcases hg.2 with h | h
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, h, rfl⟩)
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, h, rfl⟩)
  have := (card_le_card sub).trans (List.toFinset_card_le _)
  simp only [card_range, List.length_cons, ends, List.length_append, List.length_map] at this
  omega

private def ringSize (i : Input) := 80 * (i.2.length + 1) * (i.2.length + 1) + 1

private def target (i : Input) : TravelingTournamentInstance :=
  let teams := List.range (ringSize i + 1)
  (teams.map fun a => teams.map (dist i a), budget i.1 (ringSize i))

private theorem target_eq (ha : a < ringSize i + 1) (hb : b < ringSize i + 1) :
    distance (target i) a b = dist i a b := by
  simp only [distance, target, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range ha, List.getElem?_range hb, Option.map_some, Option.getD_some]

private theorem target_wf (i : Input) (hm : 0 < ringSize i) (ho : Odd (ringSize i)) :
    WellFormed (target i) := by
  have he : numTeams (target i) = ringSize i + 1 := by simp [numTeams, target]
  rw [WellFormed, he]
  refine ⟨by omega, ho.add_one, ?_, ?_, ?_, ?_⟩
  · simp [target]
  · intro a ha
    rw [target_eq ha ha]; by_cases hv : a < i.1 <;> simp [dist, hv]
  · intro a ha b hb
    rw [target_eq ha hb, target_eq hb ha, dist_symm]
  · intro a ha b hb c hc
    rw [target_eq ha hc, target_eq ha hb, target_eq hb hc]
    exact dist_triangle i a b c

private theorem target_correct (hn : 0 < i.1) (hb : i.1 < 2 * (i.2.length + 1)) :
    HamiltonianPathUndirectedFeasible i ↔
      WellFormed (target i) ∧ UnconstrainedTravelingTournamentFeasible (target i) := by
  have hm : 20 * (i.1 + 1) * (i.1 + 1) < ringSize i := by
    unfold ringSize
    nlinarith [Nat.mul_self_le_mul_self (show i.1 + 1 ≤ 2 * (i.2.length + 1) by omega)]
  have hbig : 2 * i.1 < ringSize i := by nlinarith
  have ho : Odd (ringSize i) := ⟨40 * (i.2.length + 1) * (i.2.length + 1), by
    unfold ringSize; ring⟩
  have he : numTeams (target i) = ringSize i + 1 := by simp [numTeams, target]
  have travel {o h} (hs : IsDoubleRoundRobin (ringSize i + 1) o h) :
      totalTravel (distance (target i)) (ringSize i + 1) o h =
        totalTravel (dist i) (ringSize i + 1) o h := by
    apply sum_congr rfl
    intro t ht
    rw [mem_range] at ht
    have hv (r : ℕ) (hr : r < 2 * ringSize i) : venue o h t r < ringSize i + 1 := by
      unfold venue
      split
      · exact ht
      exact (hs.1 t ht r hr).1
    simp only [numRounds, Nat.add_sub_cancel]
    rw [target_eq ht (hv 0 (by omega)), target_eq (hv _ (by omega)) ht]
    congr 2
    apply sum_congr rfl
    intro r hr
    rw [mem_range] at hr
    exact target_eq (hv r (by omega)) (hv (r + 1) (by omega))
  rw [UnconstrainedTravelingTournamentFeasible, he]
  constructor
  · intro hp
    obtain ⟨o, h, hs, hc⟩ := schedule_of_path hn hbig ho hp
    exact ⟨target_wf i (by omega) ho, o, h, hs, (travel hs).le.trans hc⟩
  · rintro ⟨-, o, h, hs, hc⟩
    rw [travel hs] at hc
    exact path_of_schedule hn hm hs hc

private def validEdge (i : Input) (e : ℕ × ℕ) : Bool :=
  decide (e.1 < i.1) && decide (e.2 < i.1) && !decide (e.1 = e.2) &&
    decide (i.2.count e = 1) && decide (i.2.count (e.2, e.1) = 0)

private def valid (i : Input) : Bool :=
  decide (0 < i.1) && decide (i.1 < 2 * (i.2.length + 1)) &&
    decide (i.2.countP (fun e => !validEdge i e) = 0)

private theorem valid_iff (i : Input) : valid i = true ↔
    HamiltonianPathUndirected.WellFormed i ∧ i.1 < 2 * (i.2.length + 1) := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.countP_eq_zero,
    Bool.not_eq_true', Bool.not_eq_false, validEdge, decide_eq_false_iff_not,
    List.count_eq_zero, HamiltonianPathUndirected.WellFormed, List.nodup_iff_count_eq_one]
  grind

private def convert (i : Input) : TravelingTournamentInstance :=
  if valid i then target i else ([], 0)

private def reduce (x : List Bool) :=
  bitEncode ((bitDecode (α := Input) x).elim (([], 0) : TravelingTournamentInstance) convert)

private theorem reduce_correct (x : List Bool) : hamiltonianPathUndirectedDec x =
    unconstrainedTravelingTournamentDec (reduce x) := by
  have accepts (z : TravelingTournamentInstance) :
      unconstrainedTravelingTournamentDec (bitEncode z) = true ↔
        WellFormed z ∧ UnconstrainedTravelingTournamentFeasible z := by
    simp [unconstrainedTravelingTournamentDec]
  rw [hamiltonianPathUndirectedDec, reduce, Bool.eq_iff_iff, accepts]
  cases bitDecode (α := Input) x with
  | none => simp [WellFormed, numTeams]
  | some i =>
    simp only [Option.elim_some, decide_eq_true_eq]
    rw [convert]
    split
    next h =>
      obtain ⟨hw, hb⟩ := (valid_iff i).mp h
      exact (and_iff_right hw).trans (target_correct hw.1 hb)
    next h =>
      have hno : ¬ WellFormed ([], 0) := by simp [WellFormed, numTeams]
      simp only [hno, false_and, iff_false]
      exact fun ⟨hw, hp⟩ => h ((valid_iff i).mpr ⟨hw, small hw.1 hp⟩)

/-! ### Polynomial time on the canonical bitstring encoding -/

open PolyRaw

private theorem polyCountP {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} (hl : PolyRaw l) (f : α → β → Bool)
    (hf : PolyRaw (fun q : α × β => f q.1 q.2)) :
    PolyRaw (fun a => (l a).countP (f a)) := by
  refine ((hl.listFlatMap (f := fun a b => if f a b then [true] else [])
    (hf.ite (const [true]) nil)).comp length).congr fun a => ?_
  induction l a with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.countP_cons]
    cases f a b <;> simp [Nat.add_comm]

private theorem polyCount {α : Type} [BitstringEncoding α]
    {l : α → List (ℕ × ℕ)} {u v : α → ℕ} (hl : PolyRaw l) (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw (fun a => (l a).count (u a, v a)) := by
  simp only [List.count_eq_countP]
  apply polyCountP hl
  refine (boolOp (· && ·) ((pair (snd.comp fst) (fst.comp hu)).comp natEq)
    ((pair (snd.comp snd) (fst.comp hv)).comp natEq)).congr ?_
  intro q
  rw [Bool.eq_iff_iff]
  simp [Prod.ext_iff]

private theorem polyValid : PolyRaw valid := by
  have hn : PolyRaw (fun q : Input × (ℕ × ℕ) => q.1.1) := fst.comp fst
  have he : PolyRaw (fun q : Input × (ℕ × ℕ) => q.1.2) := fst.comp snd
  have hu : PolyRaw (fun q : Input × (ℕ × ℕ) => q.2.1) := snd.comp fst
  have hv : PolyRaw (fun q : Input × (ℕ × ℕ) => q.2.2) := snd.comp snd
  have hedge : PolyRaw (fun q : Input × (ℕ × ℕ) => validEdge q.1 q.2) :=
    boolOp (· && ·) (boolOp (· && ·)
      (boolOp (fun a b => a && !b) (boolOp (· && ·) ((hu.pair hn).comp natLt)
        ((hv.pair hn).comp natLt)) ((hu.pair hv).comp natEq))
      (((polyCount he hu hv).pair (const 1)).comp natEq))
      (((polyCount he hv hu).pair (const 0)).comp natEq)
  have hbad := polyCountP (α := Input) snd (fun i e => !validEdge i e)
    (boolOp (fun a _ => !a) hedge (const true))
  exact boolOp (· && ·) (boolOp (· && ·) ((pair (const 0) fst).comp natLt)
    ((pair fst ((const 2).natMul ((snd.comp length).comp succ))).comp natLt))
    ((hbad.pair (const 0)).comp natEq)

private theorem polyDist : PolyRaw (fun q : (Input × ℕ) × ℕ => dist q.1.1 q.1.2 q.2) := by
  have hn : PolyRaw (fun q : (Input × ℕ) × ℕ => q.1.1.1) := fst.comp (fst.comp fst)
  have he : PolyRaw (fun q : (Input × ℕ) × ℕ => q.1.1.2) := fst.comp (fst.comp snd)
  have hu : PolyRaw (fun q : (Input × ℕ) × ℕ => q.1.2) := fst.comp snd
  have hv : PolyRaw (fun q : (Input × ℕ) × ℕ => q.2) := snd
  have h₁ := (hu.pair hn).comp natLt
  have h₂ := (hv.pair hn).comp natLt
  have hedge := boolOp (· || ·) ((pair (const 0) (polyCount he hu hv)).comp natLt)
    ((pair (const 0) (polyCount he hv hu)).comp natLt)
  refine (h₁.ite (h₂.ite (((hu.pair hv).comp natEq).ite (const 0)
    (hedge.ite (const 1) (const 2))) (const 1)) (h₂.ite (const 1) (const 0))).congr ?_
  intro q
  simp [dist, List.count_pos_iff]

private theorem polyConvert : PolyRaw convert := by
  have hl : PolyRaw (fun i : Input => i.2.length + 1) := (snd.comp length).comp succ
  have hm : PolyRaw ringSize := (((const 80).natMul hl).natMul hl).comp succ
  have ht : PolyRaw (fun i : Input => List.range (ringSize i + 1)) := by
    open Polynomial in
      refine PolyRaw.range (hm.comp succ) (C 80 * (X + 1) * (X + 1) + C 2) fun i => ?_
    have he := length_le_encode_list i.2
    have hb : i.2.length + 1 ≤ (bitEncode i).length + 1 := by
      rw [encode_prod, List.length_append]; omega
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, ringSize]
    nlinarith [Nat.mul_self_le_mul_self hb]
  have hmat := ht.listMap (f := fun i a => (List.range (ringSize i + 1)).map (dist i a))
    ((fst.comp ht).listMap (f := fun q => dist q.1 q.2) polyDist)
  have hn : PolyRaw (fun i : Input => i.1 + 1) := fst.comp succ
  have hb := ((hm.comp succ).natMul hn).natAdd (((const 12).natMul hn).natMul hn)
  exact polyValid.ite (hmat.pair hb) (const ([], 0))

/-- **SAT reduces to UNCONSTRAINED TRAVELING TOURNAMENT PROBLEM.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Bhattacharyya (2016), Theorem 1.1. -/
public theorem satDec_polyManyOneRed_unconstrainedTravelingTournament :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec unconstrainedTravelingTournamentDec :=
  HamiltonianPathUndirected.satDec_polyManyOneRed_hamiltonianPathUndirected.trans
    ⟨reduce, (PolyRaw.decodeElim
      (polyCanonical_prod polyCanonical_nat
        (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
      (polyDecodable_prod polyDecodable_nat
        (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
      polyConvert ([], 0)).comp KeyTheorems.PHCollapse.polyEncode, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.UnconstrainedTravelingTournament
