/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BusOutDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Complexity.NPComplete.ThreeColorabilityC6FreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Algebra.BigOperators.Fin

/-!
# BUS OUT belongs to NP

In the smartphone game Bus Out, a configuration `(G, Q, S)` consists of a congestion graph `G`,
whose vertices are the buses in traffic, each labeled with a color and a capacity, with an edge from
a bus to each bus that blocks it (a bus is free when its out-degree is zero); a passenger queue `Q`,
a sequence of colors; and a spot occupancy state `S`, whose entries are the parking spots, each
empty (`ε`) or holding a bus `(x, k)` of color `x` with `k` remaining seats. A configuration can
move to `(G', Q', S')` when
* (dispatch) `Q' = Q`, `G'` is `G` minus a free vertex labeled `(x, k)`, and `S'` is `S` with
  an `ε` replaced by `(x, k)`; or
* (board) `G' = G`, `Q'` is `Q` with its first element `x` removed, and `S'` is `S` with an
  element `(x, k + 1)` replaced by `(x, k)` for some `k ≥ 1`, or `(x, 1)` replaced by `ε`;
and whenever a board move is applicable it takes place before the player dispatches a bus.
A configuration is solvable if some sequence of moves empties it (no buses in traffic, no
passengers, all spots empty). The instances of BUSOUT are the eligible configurations (`G` has
no cycle, and for every color the total capacity of its buses equals its number of passengers)
whose spot state is `εˢ`, `s` empty spots; capacities and `s` are positive integers.

INSTANCE: an eligible configuration `(G, Q, εˢ)`.
QUESTION: is it solvable?

The buses are `Fin n`, given by their labels `(color, capacity)`; a pair `(u, v)` in the edge
list means that bus `v` blocks bus `u`. Colors are natural numbers. A state records the set of
buses still in traffic, the remaining queue (first passenger first), and the `s` spots.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

This module proves `MetaMathlibExt.Complexity.NPComplete.BusOut.busOut_mem_NP`: BUS OUT belongs
to NP. The polynomial-time many-one reduction from SAT, `satDec_polyManyOneRed_busOut`, is proved
in `CSLibExt.Complexity.NPComplete.BusOutSatDecPolyManyOneRedBusOut`.

Source: [T. Ishibashi, R. Yoshinaka and A. Shinohara, *BusOut is NP-complete* (Section 2 and
Theorem 2)][ishibashi2025busout] (not read; unverified).
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.BusOut

/-! ### What an emptying run forces -/

/-- The seats of colour `x` in a spot. -/
private def seatsIn (x : ℕ) : Option (ℕ × ℕ) → ℕ
  | some b => if b.1 = x then b.2 else 0
  | none => 0

/-- The capacities of the colour-`x` buses in traffic plus the colour-`x` seats in the spots. -/
private def supply (i : BusOutInstance) (x : ℕ) (c : State i) : ℕ :=
  (∑ u ∈ c.1 with (i.1.get u).1 = x, (i.1.get u).2) + (c.2.2.map (seatsIn x)).sum

private theorem sum_set_add {L : List ℕ} {j : ℕ} (hj : j < L.length) (a : ℕ) :
    (L.set j a).sum + L[j] = L.sum + a := by
  induction L generalizing j with
  | nil => simp at hj
  | cons b L ih =>
    cases j with
    | zero => simp only [List.set_cons_zero, List.sum_cons, List.getElem_cons_zero]; omega
    | succ j =>
      have := ih (j := j) (by simpa using hj)
      simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]
      omega

/-- A move keeps the supply of a colour minus its queued passengers. -/
private theorem supply_step {i : BusOutInstance} {c c' : State i} (h : Step i c c') (x : ℕ) :
    supply i x c + c'.2.1.count x = supply i x c' + c.2.1.count x := by
  rcases h with ⟨y, q, j, k, hq, hj, rfl⟩ | ⟨-, u, hu, -, j, hj, rfl⟩
  · obtain ⟨hjl, hget⟩ := List.getElem?_eq_some_iff.1 hj
    have hs := sum_set_add (L := c.2.2.map (seatsIn x)) (j := j) (by simpa using hjl)
      (seatsIn x (if k = 0 then none else some (y, k)))
    simp only [List.getElem_map, hget] at hs
    simp only [supply, hq, List.count_cons, List.map_set]
    by_cases hyx : y = x <;> by_cases hk : k = 0 <;> simp [seatsIn, hyx, hk] at hs ⊢ <;> omega
  · obtain ⟨hjl, hget⟩ := List.getElem?_eq_some_iff.1 hj
    have hs := sum_set_add (L := c.2.2.map (seatsIn x)) (j := j) (by simpa using hjl)
      (seatsIn x (some (i.1.get u)))
    simp only [List.getElem_map, hget] at hs
    have h0 : seatsIn x none = 0 := rfl
    have hsum : (∑ v ∈ c.1.erase u with (i.1.get v).1 = x, (i.1.get v).2) +
        seatsIn x (some (i.1.get u)) = ∑ v ∈ c.1 with (i.1.get v).1 = x, (i.1.get v).2 := by
      rw [Finset.filter_erase]
      by_cases hux : (i.1.get u).1 = x
      · have hs' : seatsIn x (some (i.1.get u)) = (i.1.get u).2 := ite_eq_left hux
        rw [hs']
        exact Finset.sum_erase_add _ _ (Finset.mem_filter.2 ⟨hu, hux⟩)
      · have hs' : seatsIn x (some (i.1.get u)) = 0 := ite_eq_right hux
        rw [hs', add_zero, Finset.erase_eq_of_notMem (s := c.1.filter fun v => (i.1.get v).1 = x)
          (a := u) fun h => hux (Finset.mem_filter.1 h).2]
    simp only [supply, List.map_set]
    omega

private theorem supply_run {i : BusOutInstance} {c c' : State i}
    (h : Relation.ReflTransGen (Step i) c c') (x : ℕ) :
    supply i x c + c'.2.1.count x = supply i x c' + c.2.1.count x := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    have := supply_step hs x
    omega

private theorem sum_ite_eq_filter (l : List (ℕ × ℕ)) (x : ℕ) :
    (l.map fun b => if b.1 = x then b.2 else 0).sum =
      ((l.filter fun b => b.1 = x).map Prod.snd).sum := by
  induction l with
  | nil => rfl
  | cons b l ih => by_cases hb : b.1 = x <;> simp [hb, ih]

private theorem sum_filter_eq (l : List (ℕ × ℕ)) (x : ℕ) :
    ∑ u ∈ (Finset.univ : Finset (Fin l.length)) with (l.get u).1 = x, (l.get u).2 =
      ((l.filter fun b => b.1 = x).map Prod.snd).sum := by
  rw [Finset.sum_filter, ← sum_ite_eq_filter,
    ← Fin.sum_univ_fun_getElem l fun b => if b.1 = x then b.2 else 0]
  rfl

/-- In an emptying run, the capacities of each colour add up to its passengers. -/
private theorem colourSum_of_feasible {i : BusOutInstance} (h : BusOutFeasible i) (x : ℕ) :
    ((i.1.filter fun b => b.1 = x).map Prod.snd).sum = i.2.2.1.count x := by
  have := supply_run h x
  simp only [supply, Finset.filter_empty, Finset.sum_empty, List.map_replicate, seatsIn,
    List.sum_replicate, smul_eq_mul, mul_zero, add_zero, List.count_nil, zero_add] at this
  rw [← sum_filter_eq]
  omega

/-- In an emptying run, no bus lies on a blocking cycle. -/
private theorem acyclic_of_feasible {i : BusOutInstance} (h : BusOutFeasible i)
    (u : Fin i.1.length) : ¬ Relation.TransGen (Blocks i) u u := by
  -- Along the run: a bus out of traffic has its blockers out of traffic, and lies on no cycle.
  suffices key : ∀ c, Relation.ReflTransGen (Step i)
      (Finset.univ, i.2.2.1, List.replicate i.2.2.2 none) c →
      (∀ u w, Blocks i u w → u ∉ c.1 → w ∉ c.1) ∧
        ∀ u, u ∉ c.1 → ¬ Relation.TransGen (Blocks i) u u from
    (key _ h).2 u (Finset.notMem_empty u)
  intro c hc
  induction hc with
  | refl =>
    exact ⟨fun u _ _ hu => absurd (Finset.mem_univ u) hu,
      fun u hu => absurd (Finset.mem_univ u) hu⟩
  | @tail b _ _ hs ih =>
    obtain ⟨h₁, h₂⟩ := ih
    rcases hs with ⟨y, q, j, k, -, -, rfl⟩ | ⟨-, u₀, hu₀, hfree, j, -, rfl⟩
    · exact ⟨h₁, h₂⟩
    · have reach : ∀ w v, w ∉ b.1 → Relation.ReflTransGen (Blocks i) w v → v ∉ b.1 := by
        intro w v hw hwv
        induction hwv with
        | refl => exact hw
        | tail _ hb ih' => exact h₁ _ _ hb ih'
      refine ⟨fun u w hb hu => ?_, fun u hu hcyc => ?_⟩
      · simp only [Finset.mem_erase, not_and_or, not_not, ne_eq] at hu ⊢
        rcases hu with rfl | hu
        · exact Or.inr fun hw => hfree w hw hb
        · exact Or.inr (h₁ u w hb hu)
      · simp only [Finset.mem_erase, not_and_or, not_not, ne_eq] at hu
        rcases hu with rfl | hu
        · obtain ⟨w, hb, hwu⟩ := Relation.TransGen.head'_iff.1 hcyc
          exact reach w u (fun hw => hfree w hw hb) hwu hu₀
        · exact h₂ u hu hcyc

/-! ### Compact states -/

/-- A bus record: its index, its phase (`0` in traffic, `1` parked, `2` gone), its spot, its
remaining seats, its colour and its capacity. -/
private abbrev BusRec := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

private def recIdx (r : BusRec) : ℕ := r.1
private def recPhase (r : BusRec) : ℕ := r.2.1
private def recSpot (r : BusRec) : ℕ := r.2.2.1
private def recSeats (r : BusRec) : ℕ := r.2.2.2.1
private def recColour (r : BusRec) : ℕ := r.2.2.2.2.1
private def recCap (r : BusRec) : ℕ := r.2.2.2.2.2

/-- A state of the run: its position, the passengers boarded so far, the bus records, and the
move made from it: a board (`true`) or a dispatch (`false`), with its bus and its spot. The last
state of a run makes no move, and there these three move fields are placeholders. -/
private abbrev RunSt := ℕ × ℕ × List BusRec × Bool × ℕ × ℕ

private def stPos (S : RunSt) : ℕ := S.1
private def stBoarded (S : RunSt) : ℕ := S.2.1
private def stRecs (S : RunSt) : List BusRec := S.2.2.1
private def stBoard (S : RunSt) : Bool := S.2.2.2.1
private def stBus (S : RunSt) : ℕ := S.2.2.2.2.1
private def stSpot (S : RunSt) : ℕ := S.2.2.2.2.2

/-- The colour and seats of the bus parked at spot `j`, if any. -/
private def spotOf (R : List BusRec) (j : ℕ) : Option (ℕ × ℕ) :=
  (R.find? fun r => recPhase r == 1 && recSpot r == j).map fun r => (recColour r, recSeats r)

/-- The configuration that `p` boardings and the records `R` stand for. -/
private def conc (i : BusOutInstance) (p : ℕ) (R : List BusRec) : State i :=
  (Finset.univ.filter fun v : Fin i.1.length => recPhase (R.getD v default) = 0,
    i.2.2.1.drop p, (List.range i.2.2.2).map (spotOf R))

/-- Parked buses sit in distinct spots below `s`. -/
private def SpotsOk (s : ℕ) (R : List BusRec) : Prop :=
  (∀ r ∈ R, recPhase r = 1 → recSpot r < s) ∧
    ∀ (a b : ℕ) (ha : a < R.length) (hb : b < R.length), recPhase R[a] = 1 →
      recPhase R[b] = 1 → recSpot R[a] = recSpot R[b] → a = b

/-- The records list the buses in order, with their colours and capacities. -/
private def recsOk (B : List (ℕ × ℕ)) (R : List BusRec) : Bool :=
  (decide (R.length = B.length) &&
      (R.zip B).all fun q => recColour q.1 == q.2.1 && recCap q.1 == q.2.2) &&
    recIdx (R.headD default) == 0 &&
    R.all fun r => !decide (recIdx r + 1 < R.length) ||
      recIdx (R.getD (recIdx r + 1) default) == recIdx r + 1

/-- The fields that no move changes: index, colour and capacity. -/
private def keeps (r r' : BusRec) : Bool :=
  recIdx r' == recIdx r && recColour r' == recColour r && recCap r' == recCap r

/-- The record is unchanged. -/
private def unchanged (r r' : BusRec) : Bool :=
  keeps r r' && recPhase r' == recPhase r && recSpot r' == recSpot r && recSeats r' == recSeats r

/-- A passenger of colour `x` boards bus `u` at spot `j`: the bus loses a seat and leaves when
none is left; the other buses are unchanged. -/
private def boardsOk (u j x : ℕ) (r r' : BusRec) : Bool :=
  if recIdx r == u then
    keeps r r' && recPhase r == 1 && recSpot r == j && recColour r == x && recSpot r' == j &&
      recSeats r' + 1 == recSeats r &&
        if recSeats r' == 0 then recPhase r' == 2 else recPhase r' == 1
  else unchanged r r'

/-- Bus `u` leaves traffic for spot `j` with all its seats; the other buses are unchanged. -/
private def dispatchesOk (u j : ℕ) (r r' : BusRec) : Bool :=
  if recIdx r == u then
    keeps r r' && recPhase r == 0 && recPhase r' == 1 && recSpot r' == j &&
      recSeats r' == recCap r
  else unchanged r r'

/-- The local checks of the move recorded in `S` against `S'`. The bus index is in range. For a
board, a passenger is left, the boarded count goes up by one, and the two record lists have equal
length with each pair of records passing `boardsOk`. For a dispatch, when a passenger is left no
parked record has the colour of the next passenger in the queue, no record in traffic is the
target of an edge from the bus, the spot is in range and no parked record uses it, the boarded
count is unchanged, and the two record lists have equal length with each pair passing
`dispatchesOk`. These are moves of the game only for records that represent a configuration: one
record per bus, in order (`recsOk`), with parked buses in distinct spots in range (`SpotsOk`);
`step_sound` assumes both. -/
private def moveOk (i : BusOutInstance) (S S' : RunSt) : Bool :=
  decide (stBus S < i.1.length) &&
    if stBoard S then
      decide (stBoarded S < i.2.2.1.length) && stBoarded S' == stBoarded S + 1 &&
        (decide ((stRecs S).length = (stRecs S').length) && ((stRecs S).zip (stRecs S')).all
          fun q => boardsOk (stBus S) (stSpot S) (i.2.2.1.getD (stBoarded S) 0) q.1 q.2)
    else
      !(decide (stBoarded S < i.2.2.1.length) && (stRecs S).any fun r =>
          recPhase r == 1 && recColour r == i.2.2.1.getD (stBoarded S) 0) &&
        (stRecs S).all (fun r => recPhase r != 0 || !i.2.1.contains (stBus S, recIdx r)) &&
        decide (stSpot S < i.2.2.2) &&
        (stRecs S).all (fun r => recPhase r != 1 || recSpot r != stSpot S) &&
        stBoarded S' == stBoarded S &&
        (decide ((stRecs S).length = (stRecs S').length) && ((stRecs S).zip (stRecs S')).all
          fun q => dispatchesOk (stBus S) (stSpot S) q.1 q.2)

/-- The boarded count equals the number of passengers and every record is in phase `2` (gone).
With one record per bus, such a state stands for the empty configuration (`conc_final`); the
converse needs the conditions of `final_of_conc`. -/
private def isFinal (i : BusOutInstance) (S : RunSt) : Bool :=
  decide (i.2.2.1.length = stBoarded S) && (stRecs S).all fun r => recPhase r == 2

/-- The first state: position `0`, nobody boarded, every bus in traffic. -/
private def isStart (S : RunSt) : Bool :=
  stPos S == 0 && stBoarded S == 0 && (stRecs S).all fun r => recPhase r == 0

/-- The check of an instance against a run. -/
private def check (i : BusOutInstance) (c : List RunSt) : Bool :=
  (i.2.1.all fun e => decide (e.1 < i.1.length) && decide (e.2 < i.1.length)) &&
    (i.1.all fun b => decide (0 < b.2)) && decide (0 < i.2.2.2) &&
    isStart (c.headD default) && c.any (isFinal i) && c.all (fun S => recsOk i.1 (stRecs S)) &&
    c.all fun S => isFinal i S || (decide (stPos S + 1 < c.length) &&
      stPos (c.getD (stPos S + 1) default) == stPos S + 1 &&
        moveOk i S (c.getD (stPos S + 1) default))

/-! ### Records and spots -/

private theorem recsOk_spec {B : List (ℕ × ℕ)} {R : List BusRec} (h : recsOk B R = true) :
    R.length = B.length ∧ ∀ k (hk : k < R.length) (hk' : k < B.length), recIdx R[k] = k ∧
      recColour R[k] = B[k].1 ∧ recCap R[k] = B[k].2 := by
  simp only [recsOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at h
  obtain ⟨⟨⟨hlen, hzip⟩, hhead⟩, hnext⟩ := h
  refine ⟨hlen, fun k hk hk' => ⟨?_, ?_⟩⟩
  · induction k with
    | zero =>
      cases R with
      | nil => simp at hk
      | cons r R => simpa using hhead
    | succ k ih =>
      have h := hnext R[k] (List.getElem_mem _)
      rw [ih (by omega) (by omega)] at h
      rcases h with h | h
      · omega
      · rwa [List.getD_eq_getElem _ _ hk] at h
  · have hm : (R[k], B[k]) ∈ R.zip B := by
      have hz : k < (R.zip B).length := by simp; omega
      have := List.getElem_mem hz
      rwa [List.getElem_zip] at this
    exact hzip _ hm

private theorem all_zip_spec {α β : Type} (f : α → β → Bool) :
    ∀ (l : List α) (l' : List β) (h : l.length = l'.length),
      (l.zip l').all (fun q => f q.1 q.2) = true ↔
        ∀ k (hk : k < l.length), f l[k] (l'[k]'(h ▸ hk)) = true
  | [], [], _ => by simp
  | a :: l, b :: l', h => by
    have ih := all_zip_spec f l l' (by simpa using h)
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h₀, h₁⟩ k hk
      cases k with
      | zero => simpa using h₀
      | succ k => simpa using h₁ k (by simpa using hk)
    · intro h'
      exact ⟨h' 0 (by simp), fun k hk => h' (k + 1) (by simpa using hk)⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

private theorem find?_set_of_false {α : Type} (P : α → Bool) (a : α) :
    ∀ (l : List α) (u : ℕ) (hu : u < l.length), P l[u] = false → P a = false →
      (l.set u a).find? P = l.find? P
  | b :: l, 0, _, hb, ha => by
    simp only [List.getElem_cons_zero] at hb
    simp [hb, ha]
  | b :: l, u + 1, hu, hb, ha => by
    simp only [List.set_cons_succ, List.find?_cons]
    rw [find?_set_of_false P a l u (by simpa using hu) (by simpa using hb) ha]

private theorem spotOf_eq_none {R : List BusRec} {j : ℕ}
    (h : ∀ r ∈ R, recPhase r = 1 → recSpot r ≠ j) : spotOf R j = none := by
  simp only [spotOf, Option.map_eq_none_iff, List.find?_eq_none, Bool.and_eq_true, beq_iff_eq]
  exact fun r hr ⟨h₁, h₂⟩ => h r hr h₁ h₂

private theorem spotOf_eq_some {s : ℕ} {R : List BusRec} (hS : SpotsOk s R) {a : ℕ}
    (ha : a < R.length) (hp : recPhase R[a] = 1) :
    spotOf R (recSpot R[a]) = some (recColour R[a], recSeats R[a]) := by
  have hx : (recPhase R[a] == 1 && recSpot R[a] == recSpot R[a]) = true := by rw [hp]; simp
  obtain ⟨r, hr⟩ : ∃ r, R.find? (fun r => recPhase r == 1 && recSpot r == recSpot R[a]) = some r :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨R[a], List.getElem_mem ha, hx⟩)
  have hP := List.find?_some hr
  simp only [Bool.and_eq_true, beq_iff_eq] at hP
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some hr)
  obtain rfl := hS.2 m a hm ha hP.1 hp hP.2
  simp [spotOf, hr]

private theorem spotOf_eq_some_iff {R : List BusRec} {j : ℕ} {o : ℕ × ℕ}
    (h : spotOf R j = some o) : ∃ r ∈ R, recPhase r = 1 ∧ recSpot r = j ∧
      (recColour r, recSeats r) = o := by
  simp only [spotOf, Option.map_eq_some_iff] at h
  obtain ⟨r, hr, rfl⟩ := h
  have hP := List.find?_some hr
  simp only [Bool.and_eq_true, beq_iff_eq] at hP
  exact ⟨r, List.mem_of_find?_eq_some hr, hP.1, hP.2, rfl⟩

private theorem eq_of_unchanged {r r' : BusRec} (h : unchanged r r' = true) : r' = r := by
  obtain ⟨a, b, c, d, e, f⟩ := r
  obtain ⟨a', b', c', d', e', f'⟩ := r'
  simp only [unchanged, keeps, recIdx, recPhase, recSpot, recSeats, recColour, recCap,
    Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩ := h
  subst_vars
  rfl

private theorem unchanged_self (r : BusRec) : unchanged r r = true := by
  simp [unchanged, keeps]

/-- A position-wise check that leaves every record but bus `u`'s unchanged sets one record. -/
private theorem eq_set_of_zip {R R' : List BusRec} {P : BusRec → BusRec → Bool} {u : ℕ}
    (hidx : ∀ k (hk : k < R.length), recIdx R[k] = k) (hlen : R.length = R'.length)
    (hu : u < R.length) (hP : ∀ r r', recIdx r ≠ u → P r r' = true → r' = r)
    (hall : (R.zip R').all (fun q => P q.1 q.2) = true) :
    R' = R.set u (R'[u]'(hlen ▸ hu)) ∧ P R[u] (R'[u]'(hlen ▸ hu)) = true := by
  rw [all_zip_spec P R R' hlen] at hall
  refine ⟨List.ext_getElem (by simp [hlen]) fun k h₁ h₂ => ?_, hall u hu⟩
  rw [List.getElem_set]
  split_ifs with hk
  · subst hk
    rfl
  · exact hP _ _ (by rw [hidx k (by omega)]; exact Ne.symm hk) (hall k (by omega))

/-- The spots list changes only at `j` when `spotOf` changes only there. -/
private theorem spots_set {s : ℕ} {R R' : List BusRec} {j : ℕ} {o : Option (ℕ × ℕ)}
    (h : ∀ k, k ≠ j → spotOf R' k = spotOf R k) (hj' : spotOf R' j = o) :
    (List.range s).map (spotOf R') = ((List.range s).map (spotOf R)).set j o := by
  refine List.ext_getElem (by simp) fun k h₁ h₂ => ?_
  simp only [List.getElem_map, List.getElem_range, List.getElem_set]
  split_ifs with hk
  · subst hk
    exact hj'
  · exact h k (Ne.symm hk)

/-- Setting a record whose new spot is free keeps the spots distinct and below `s`. -/
private theorem spotsOk_set {s : ℕ} {R : List BusRec} (hS : SpotsOk s R) {u : ℕ} {r' : BusRec}
    (hr' : recPhase r' = 1 → recSpot r' < s ∧
      ∀ m (hm : m < R.length), m ≠ u → recPhase R[m] = 1 → recSpot R[m] ≠ recSpot r') :
    SpotsOk s (R.set u r') := by
  refine ⟨fun r hr hp => ?_, fun a b ha hb hpa hpb hab => ?_⟩
  · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hr
    rw [List.getElem_set] at hp ⊢
    split_ifs at hp ⊢ with hmu
    · exact (hr' hp).1
    · exact hS.1 _ (List.getElem_mem _) hp
  · simp only [List.length_set] at ha hb
    simp only [List.getElem_set] at hpa hpb hab
    split_ifs at hpa hpb hab with hua hub hub
    · exact hua.symm.trans hub
    · exact absurd hab.symm ((hr' hpa).2 b hb (Ne.symm hub) hpb)
    · exact absurd hab ((hr' hpb).2 a ha (Ne.symm hua) hpa)
    · exact hS.2 a b ha hb hpa hpb hab

/-- The configuration after setting the record of the parked bus `u` to a record `r'` with the
same spot and colour, in phase `2` when `r'` has no seat left and in phase `1` otherwise: one more
passenger has boarded, and the spot of `u` shows the seats of `r'`, or is empty when none is left.
The record keeps its spot index even when the spot empties. No seat decrement is required here;
the caller supplies it. The lemma assumes one record per bus and `SpotsOk`, and preserves
`SpotsOk`. -/
private theorem conc_board {i : BusOutInstance} {p : ℕ} {R : List BusRec} {u : ℕ} {r' : BusRec}
    (hlen : R.length = i.1.length) (hS : SpotsOk i.2.2.2 R) (hu : u < R.length)
    (hpark : recPhase R[u] = 1) (hspot : recSpot r' = recSpot R[u])
    (hph : recPhase r' = if recSeats r' = 0 then 2 else 1) (hcol : recColour r' = recColour R[u]) :
    SpotsOk i.2.2.2 (R.set u r') ∧
      conc i (p + 1) (R.set u r') = ((conc i p R).1, i.2.2.1.drop (p + 1),
        (conc i p R).2.2.set (recSpot R[u])
          (if recSeats r' = 0 then none else some (recColour R[u], recSeats r'))) := by
  have huniq : ∀ m (hm : m < R.length), m ≠ u → recPhase R[m] = 1 → recSpot R[m] ≠ recSpot R[u] :=
    fun m hm hmu hp heq => hmu (hS.2 m u hm hu hp hpark heq)
  have hS' : SpotsOk i.2.2.2 (R.set u r') :=
    spotsOk_set hS fun _ => ⟨hspot ▸ hS.1 _ (List.getElem_mem hu) hpark, fun m hm hmu hp =>
      hspot ▸ huniq m hm hmu hp⟩
  refine ⟨hS', ?_⟩
  simp only [conc, Prod.mk.injEq]
  refine ⟨?_, trivial, ?_⟩
  · ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [List.getD_eq_getElem (R.set u r') default (by simp; omega), List.getElem_set,
      List.getD_eq_getElem R default (by omega)]
    split_ifs with huv
    · subst huv
      rw [hpark, hph]
      split_ifs <;> simp
    · rfl
  · refine spots_set (fun k hk => ?_) ?_
    · have h₁ : (recPhase R[u] == 1 && recSpot R[u] == k) = false := by simp [hpark, Ne.symm hk]
      have h₂ : (recPhase r' == 1 && recSpot r' == k) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
        right
        rw [hspot]
        exact Ne.symm hk
      simp only [spotOf]
      rw [find?_set_of_false (fun r => recPhase r == 1 && recSpot r == k) r' R u hu h₁ h₂]
    · split_ifs with hk0
      · refine spotOf_eq_none fun r hr hp heq => ?_
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hr
        rw [List.getElem_set] at hp heq
        split_ifs at hp heq with hmu
        · simp [hph, hk0] at hp
        · exact huniq m (by simpa using hm) (Ne.symm hmu) hp heq
      · have hp' : recPhase r' = 1 := by simp [hph, hk0]
        have := spotOf_eq_some hS' (a := u) (by simpa using hu) (by simpa using hp')
        simp only [List.getElem_set_self] at this
        rw [hspot, hcol] at this
        exact this

/-- The configuration after setting the record of the bus `u` in traffic to a parked record `r'`
at the free spot `j`: bus `u` leaves traffic and spot `j` shows the colour and seats of `r'`. This
is the effect of setting the record, not necessarily a legal dispatch: `r'` may have another
colour or seat count, and the caller checks the label. The lemma assumes one record per bus and
`SpotsOk`, and preserves `SpotsOk`. -/
private theorem conc_dispatch {i : BusOutInstance} {p : ℕ} {R : List BusRec} {u j : ℕ}
    {r' : BusRec} (hlen : R.length = i.1.length) (hS : SpotsOk i.2.2.2 R) (hu : u < R.length)
    (htr : recPhase R[u] = 0) (hj : j < i.2.2.2) (hfree : ∀ r ∈ R, recPhase r = 1 → recSpot r ≠ j)
    (hph : recPhase r' = 1) (hspot : recSpot r' = j) :
    SpotsOk i.2.2.2 (R.set u r') ∧
      conc i p (R.set u r') = ((conc i p R).1.erase ⟨u, hlen ▸ hu⟩, i.2.2.1.drop p,
        (conc i p R).2.2.set j (some (recColour r', recSeats r'))) := by
  have hS' : SpotsOk i.2.2.2 (R.set u r') :=
    spotsOk_set hS fun _ => ⟨hspot ▸ hj, fun m hm _ hp => hspot ▸ hfree _ (List.getElem_mem hm) hp⟩
  refine ⟨hS', ?_⟩
  simp only [conc, Prod.mk.injEq]
  refine ⟨?_, trivial, ?_⟩
  · ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
    rw [List.getD_eq_getElem (R.set u r') default (by simp; omega), List.getElem_set,
      List.getD_eq_getElem R default (by omega)]
    split_ifs with huv
    · subst huv
      simp [hph, htr]
    · simp only [Fin.ext_iff]
      exact ⟨fun h => ⟨fun h' => huv h'.symm, h⟩, fun h => h.2⟩
  · refine spots_set (fun k hk => ?_) ?_
    · have h₁ : (recPhase R[u] == 1 && recSpot R[u] == k) = false := by simp [htr]
      have h₂ : (recPhase r' == 1 && recSpot r' == k) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
        right
        rw [hspot]
        exact Ne.symm hk
      simp only [spotOf]
      rw [find?_set_of_false (fun r => recPhase r == 1 && recSpot r == k) r' R u hu h₁ h₂]
    · have := spotOf_eq_some hS' (a := u) (by simpa using hu) (by simpa using hph)
      simp only [List.getElem_set_self] at this
      rw [hspot] at this
      exact this

/-! ### Soundness -/

private theorem spots_getElem? {s : ℕ} {R : List BusRec} {j : ℕ} (hj : j < s) :
    ((List.range s).map (spotOf R))[j]? = some (spotOf R j) := by
  rw [List.getElem?_map, List.getElem?_range hj, Option.map_some]

/-- A checked move from a state whose records represent a configuration (one record per bus, in
order, by `recsOk`, and parked buses in distinct spots in range, by `SpotsOk`) is a move of the
game between the configurations that the two states stand for, and the new records again satisfy
`SpotsOk`. -/
private theorem step_sound {i : BusOutInstance} {S S' : RunSt} (hR : recsOk i.1 (stRecs S) = true)
    (hS : SpotsOk i.2.2.2 (stRecs S)) (h : moveOk i S S' = true) :
    SpotsOk i.2.2.2 (stRecs S') ∧
      Step i (conc i (stBoarded S) (stRecs S)) (conc i (stBoarded S') (stRecs S')) := by
  obtain ⟨hlen, hspec⟩ := recsOk_spec hR
  have hidx : ∀ k (hk : k < (stRecs S).length), recIdx (stRecs S)[k] = k :=
    fun k hk => (hspec k hk (by omega)).1
  simp only [moveOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hu, h⟩ := h
  have hu' : stBus S < (stRecs S).length := by omega
  cases hb : stBoard S
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨hguard, hblock⟩, hj⟩, hfreeB⟩, hp'⟩, hl, hall⟩ := h
    obtain ⟨hR'eq, hPu⟩ := eq_set_of_zip hidx hl hu' (fun r r' hne hP => by
      simp only [dispatchesOk, (beq_eq_false_iff_ne).2 hne, Bool.false_eq_true, ↓reduceIte] at hP
      exact eq_of_unchanged hP) hall
    set r' := (stRecs S')[stBus S]'(hl ▸ hu')
    simp only [dispatchesOk, hidx _ hu', beq_self_eq_true, ↓reduceIte, keeps, Bool.and_eq_true,
      beq_iff_eq] at hPu
    obtain ⟨⟨⟨⟨⟨⟨-, hcol⟩, hcap⟩, htr⟩, hph⟩, hspot⟩, hseats⟩ := hPu
    have hfree : ∀ r ∈ stRecs S, recPhase r = 1 → recSpot r ≠ stSpot S := by
      intro r hr hp
      have := List.all_eq_true.1 hfreeB r hr
      simpa [hp] using this
    obtain ⟨hS', heq⟩ := conc_dispatch (p := stBoarded S) (hlen.trans rfl) hS hu' htr hj hfree hph
      hspot
    rw [← hR'eq] at hS' heq
    refine ⟨hS', Or.inr ⟨?_, ⟨stBus S, hu⟩, ?_, ?_, stSpot S, ?_, ?_⟩⟩
    · rintro ⟨x, q, hq, j', k, hj'⟩
      have hp : stBoarded S < i.2.2.1.length := by
        by_contra hp
        simp [conc, List.drop_eq_nil_iff.2 (Nat.le_of_not_lt hp)] at hq
      have hx : x = i.2.2.1.getD (stBoarded S) 0 := by
        simp only [conc, List.drop_eq_getElem_cons hp, List.cons.injEq] at hq
        rw [List.getD_eq_getElem _ _ hp, hq.1]
      have hj's : j' < i.2.2.2 := by
        by_contra hj's
        simp only [conc, List.getElem?_map] at hj'
        rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hj's)] at hj'
        simp at hj'
      simp only [conc, spots_getElem? hj's, Option.some.injEq] at hj'
      obtain ⟨r, hr, hr1, -, hrx⟩ := spotOf_eq_some_iff hj'
      simp only [Prod.mk.injEq] at hrx
      have : ((stRecs S).any fun r =>
          recPhase r == 1 && recColour r == i.2.2.1.getD (stBoarded S) 0) = true :=
        List.any_eq_true.2 ⟨r, hr, by simp [hr1, hrx.1, hx]⟩
      rw [decide_eq_true hp, this] at hguard
      exact absurd hguard (by decide)
    · simp only [conc, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [List.getD_eq_getElem _ _ hu']
      exact htr
    · intro v hv hbl
      simp only [conc, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [List.getD_eq_getElem _ _ (by omega)] at hv
      have := List.all_eq_true.1 hblock _ (List.getElem_mem (show (v : ℕ) < (stRecs S).length by
        omega))
      rw [hidx _ (by omega)] at this
      simp only [hv, bne_self_eq_false, Bool.false_or, Bool.not_eq_true',
        Bool.eq_false_iff, ne_eq, List.contains_iff_mem] at this
      exact this hbl
    · simp only [conc, spots_getElem? hj]
      rw [spotOf_eq_none hfree]
    · rw [hp', heq]
      simp only [conc, Prod.mk.injEq, true_and]
      congr 2
      have hb' := (hspec _ hu' hu).2
      simp only [List.get_eq_getElem]
      rw [hcol, hseats, hb'.1, hb'.2]
  · simp only [hb, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hp, hp'⟩, hl, hall⟩ := h
    obtain ⟨hR'eq, hPu⟩ := eq_set_of_zip hidx hl hu' (fun r r' hne hP => by
      simp only [boardsOk, (beq_eq_false_iff_ne).2 hne, Bool.false_eq_true, ↓reduceIte] at hP
      exact eq_of_unchanged hP) hall
    set r' := (stRecs S')[stBus S]'(hl ▸ hu')
    simp only [boardsOk, hidx _ hu', beq_self_eq_true, ↓reduceIte, keeps, Bool.and_eq_true,
      beq_iff_eq] at hPu
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, hcol⟩, -⟩, hpark⟩, hspot⟩, hx⟩, hspot'⟩, hseats⟩, hph⟩ := hPu
    have hph' : recPhase r' = if recSeats r' = 0 then 2 else 1 := by
      by_cases h0 : recSeats r' = 0 <;>
        simp only [h0, ↓reduceIte, beq_iff_eq] at hph ⊢ <;> exact hph
    obtain ⟨hS', heq⟩ := conc_board (p := stBoarded S) (hlen.trans rfl) hS hu' hpark
      (hspot'.trans hspot.symm) hph' hcol
    rw [← hR'eq] at hS' heq
    have hxQ : recColour (stRecs S)[stBus S] = i.2.2.1[stBoarded S] := by
      rw [hx, List.getD_eq_getElem _ _ hp]
    refine ⟨hS', Or.inl ⟨i.2.2.1[stBoarded S], i.2.2.1.drop (stBoarded S + 1), stSpot S,
      recSeats r', List.drop_eq_getElem_cons hp, ?_, ?_⟩⟩
    · rw [← hspot]
      simp only [conc]
      rw [spots_getElem? (hS.1 _ (List.getElem_mem hu') hpark), spotOf_eq_some hS hu' hpark, hxQ,
        ← hseats]
    · rw [hp', heq, hspot, hxQ]

private theorem spots_none {s : ℕ} {R : List BusRec} (h : ∀ r ∈ R, recPhase r ≠ 1) :
    (List.range s).map (spotOf R) = List.replicate s none := by
  rw [List.map_congr_left fun k _ => spotOf_eq_none fun r hr hp => absurd hp (h r hr)]
  simp

/-- The first state stands for `(G, Q, εˢ)`. -/
private theorem conc_start {i : BusOutInstance} {R : List BusRec} (hlen : R.length = i.1.length)
    (h : ∀ r ∈ R, recPhase r = 0) :
    conc i 0 R = (Finset.univ, i.2.2.1, List.replicate i.2.2.2 none) := by
  simp only [conc, List.drop_zero, Prod.mk.injEq, true_and]
  refine ⟨Finset.filter_true_of_mem fun v _ => ?_, spots_none fun r hr => by simp [h r hr]⟩
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact h _ (List.getElem_mem _)

/-- One record per bus, every record in phase `2`, and every passenger boarded stand for the
empty configuration. -/
private theorem conc_final {i : BusOutInstance} {R : List BusRec} (hlen : R.length = i.1.length)
    (h : ∀ r ∈ R, recPhase r = 2) :
    conc i i.2.2.1.length R = (∅, [], List.replicate i.2.2.2 none) := by
  simp only [conc, List.drop_length, Prod.mk.injEq, true_and]
  refine ⟨Finset.filter_false_of_mem fun v _ => ?_, spots_none fun r hr => by simp [h r hr]⟩
  rw [List.getD_eq_getElem _ _ (by omega), h _ (List.getElem_mem _)]
  decide

/-- **Soundness.** An instance with a checked run is well formed and solvable. -/
private theorem check_sound {i : BusOutInstance} {c : List RunSt} (h : check i c = true) :
    WellFormed i ∧ BusOutFeasible i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hE, hcap⟩, hs⟩, hstart⟩, hfin⟩, hrecs⟩, hrun⟩ := h
  rw [List.all_eq_true] at hE hcap hrecs hrun
  obtain ⟨S₀, hS₀, hfin₀⟩ := List.any_eq_true.1 hfin
  obtain ⟨a₀, ha₀, rfl⟩ := List.getElem_of_mem hS₀
  have hex : ∃ a, ∃ ha : a < c.length, isFinal i c[a] = true := ⟨a₀, ha₀, hfin₀⟩
  classical
  obtain ⟨a, ⟨ha, hfa⟩, hmin⟩ : ∃ a, (∃ ha : a < c.length, isFinal i c[a] = true) ∧
      ∀ b < a, ¬ ∃ hb : b < c.length, isFinal i c[b] = true :=
    ⟨Nat.find hex, Nat.find_spec hex, fun b hb => Nat.find_min hex hb⟩
  have hc0 : 0 < c.length := by omega
  have hhead : c.headD default = c[0] := by
    cases c with
    | nil => simp at hc0
    | cons S c => rfl
  rw [hhead] at hstart
  simp only [isStart, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hstart
  obtain ⟨⟨ht0, hp0⟩, hph0⟩ := hstart
  have key : ∀ k (hk : k ≤ a), stPos (c[k]'(by omega)) = k ∧
      SpotsOk i.2.2.2 (stRecs (c[k]'(by omega))) ∧
      Relation.ReflTransGen (Step i) (conc i 0 (stRecs c[0]))
        (conc i (stBoarded (c[k]'(by omega))) (stRecs (c[k]'(by omega)))) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨ht0, ⟨fun r hr hp => by simp [hph0 r hr] at hp, fun a b ha hb hpa => by
        simp [hph0 _ (List.getElem_mem ha)] at hpa⟩, ?_⟩
      rw [hp0]
    | succ k ih =>
      obtain ⟨htk, hSk, hrunk⟩ := ih (by omega)
      have hnf : isFinal i (c[k]'(by omega)) = false := by
        have := hmin k (by omega)
        simp only [not_exists] at this
        exact Bool.eq_false_iff.2 (this (by omega))
      have hk' := hrun _ (List.getElem_mem (show k < c.length by omega))
      simp only [hnf, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, htk] at hk'
      obtain ⟨⟨hlt, hpos⟩, hmove⟩ := hk'
      rw [List.getD_eq_getElem _ _ hlt] at hpos hmove
      obtain ⟨hS', hstep⟩ := step_sound (hrecs _ (List.getElem_mem _)) hSk hmove
      exact ⟨hpos, hS', hrunk.tail hstep⟩
  obtain ⟨-, -, hrunA⟩ := key _ le_rfl
  have hlen0 := (recsOk_spec (hrecs _ (List.getElem_mem hc0))).1
  have hlenA := (recsOk_spec (hrecs _ (List.getElem_mem ha))).1
  simp only [isFinal, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hfa
  rw [conc_start hlen0 hph0, ← hfa.1, conc_final hlenA hfa.2] at hrunA
  exact ⟨⟨fun e he => by simpa using hE e he, acyclic_of_feasible hrunA,
    fun b hb => by simpa using hcap b hb, hs, colourSum_of_feasible hrunA⟩, hrunA⟩

/-! ### Completeness -/

private theorem recsOk_of_spec {B : List (ℕ × ℕ)} {R : List BusRec} (hlen : R.length = B.length)
    (h : ∀ k (hk : k < R.length) (hk' : k < B.length), recIdx R[k] = k ∧
      recColour R[k] = B[k].1 ∧ recCap R[k] = B[k].2) : recsOk B R = true := by
  simp only [recsOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  refine ⟨⟨⟨hlen, fun q hq => ?_⟩, ?_⟩, fun r hr => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
    simp only [List.length_zip] at hk
    rw [List.getElem_zip]
    exact ⟨(h k (by omega) (by omega)).2.1, (h k (by omega) (by omega)).2.2⟩
  · cases R with
    | nil => rfl
    | cons r R => exact (h 0 (by simp) (by simp at hlen; omega)).1
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
    rw [(h k hk (by omega)).1]
    by_cases hk1 : k + 1 < R.length
    · right
      rw [List.getD_eq_getElem _ _ hk1]
      exact (h _ hk1 (by omega)).1
    · left
      omega

/-- Setting a record that keeps its index, colour and capacity keeps the records in order. -/
private theorem recsOk_set {B : List (ℕ × ℕ)} {R : List BusRec} (hR : recsOk B R = true) {u : ℕ}
    (hu : u < R.length) {r' : BusRec} (hk : keeps R[u] r' = true) :
    recsOk B (R.set u r') = true := by
  obtain ⟨hlen, hspec⟩ := recsOk_spec hR
  simp only [keeps, Bool.and_eq_true, beq_iff_eq] at hk
  refine recsOk_of_spec (by simpa using hlen) fun k hk₁ hk₂ => ?_
  rw [List.getElem_set]
  split_ifs with huk
  · subst huk
    obtain ⟨h₁, h₂, h₃⟩ := hspec u hu hk₂
    exact ⟨hk.1.1.trans h₁, hk.1.2.trans h₂, hk.2.trans h₃⟩
  · exact hspec k (by simpa using hk₁) hk₂

/-- The bounds every reachable record satisfies. -/
private def RecBounds (s : ℕ) (R : List BusRec) : Prop :=
  ∀ r ∈ R, recPhase r ≤ 2 ∧ recSpot r ≤ s ∧ recSeats r ≤ recCap r

private theorem recBounds_set {s : ℕ} {R : List BusRec} (hB : RecBounds s R) {u : ℕ} {r' : BusRec}
    (h : recPhase r' ≤ 2 ∧ recSpot r' ≤ s ∧ recSeats r' ≤ recCap r') :
    RecBounds s (R.set u r') := by
  intro r hr
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hr
  rw [List.getElem_set]
  split_ifs
  · exact h
  · exact hB _ (List.getElem_mem _)

/-- Let the records `R` with `p` boardings, `p` at most the number of passengers, represent a
configuration: one record per bus, in order (`recsOk`), parked buses in distinct spots in range
(`SpotsOk`), and the bounds of `RecBounds` (phase at most `2`, spot at most the number of spots,
seats at most the capacity). Every move of the game from the configuration they stand for is a
checked move to records of the same kind that stand for the configuration it reaches. -/
private theorem step_lift {i : BusOutInstance} {p : ℕ} {R : List BusRec} {c' : State i}
    (hR : recsOk i.1 R = true) (hS : SpotsOk i.2.2.2 R) (hB : RecBounds i.2.2.2 R)
    (hpQ : p ≤ i.2.2.1.length) (h : Step i (conc i p R) c') :
    ∃ (b : Bool) (u j p' : ℕ) (R' : List BusRec), conc i p' R' = c' ∧ recsOk i.1 R' = true ∧
      SpotsOk i.2.2.2 R' ∧ RecBounds i.2.2.2 R' ∧ u < i.1.length ∧ j < i.2.2.2 ∧
        p' ≤ i.2.2.1.length ∧
          ∀ t t' b' u' j', moveOk i (t, p, R, b, u, j) (t', p', R', b', u', j') = true := by
  obtain ⟨hlen, hspec⟩ := recsOk_spec hR
  have hidx : ∀ k (hk : k < R.length), recIdx R[k] = k := fun k hk => (hspec k hk (by omega)).1
  rcases h with ⟨x, q, j, k, hq, hj, rfl⟩ | ⟨hnc, ⟨v, hv⟩, hvt, hfree, j, hj, rfl⟩
  · -- a board
    have hp : p < i.2.2.1.length := by
      by_contra hp
      simp [conc, List.drop_eq_nil_iff.2 (Nat.le_of_not_lt hp)] at hq
    simp only [conc, List.drop_eq_getElem_cons hp, List.cons.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    have hjs : j < i.2.2.2 := by
      by_contra hjs
      simp only [conc, List.getElem?_map] at hj
      rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hjs)] at hj
      simp at hj
    simp only [conc, spots_getElem? hjs, Option.some.injEq] at hj
    obtain ⟨r, hr, hr1, hrj, hrx⟩ := spotOf_eq_some_iff hj
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hr
    simp only [Prod.mk.injEq] at hrx
    set r' : BusRec := (u, if k = 0 then 2 else 1, j, k, recColour R[u], recCap R[u])
    have hiu := hidx u hu
    simp only [recIdx] at hiu
    have hkeep : keeps R[u] r' = true := by simp [keeps, r', recIdx, recColour, recCap, hiu]
    obtain ⟨hS', heq⟩ := conc_board (p := p) (r' := r') hlen hS hu hr1 hrj.symm
      (by by_cases hk0 : k = 0 <;> simp [r', recPhase, recSeats, hk0]) rfl
    refine ⟨true, u, j, p + 1, R.set u r', ?_, recsOk_set hR hu hkeep, hS', recBounds_set hB ?_,
      by omega, hjs, hp, fun t t' b' u' j' => ?_⟩
    · rw [heq]
      simp only [conc, hrj, r', recSeats, hrx.1]
    · have h₁ := (hB _ hr).2.2
      rw [hrx.2] at h₁
      refine ⟨?_, hjs.le, ?_⟩
      · change (if k = 0 then 2 else 1) ≤ 2
        split_ifs <;> omega
      · change k ≤ recCap R[u]
        omega
    · simp only [moveOk, stBus, stBoard, stBoarded, stRecs, stSpot, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq, beq_iff_eq, List.length_set, true_and]
      refine ⟨decide_eq_true (by omega), ⟨decide_eq_true hp, trivial⟩,
        (all_zip_spec _ R _ (by simp)).2 fun m hm => ?_⟩
      rw [List.getElem_set]
      by_cases hmu : u = m
      · subst hmu
        have hr'spot : recSpot r' = j := rfl
        have hr'seats : recSeats r' = k := rfl
        have hr'phase : recPhase r' = if k = 0 then 2 else 1 := rfl
        simp only [↓reduceIte, boardsOk, hidx _ hm, beq_self_eq_true, hkeep, hr1, hrj, hrx.1,
          hrx.2, List.getD_eq_getElem _ _ hp, Bool.true_and, hr'spot, hr'seats, hr'phase]
        by_cases hk0 : k = 0 <;> simp [hk0]
      · have : (recIdx R[m] == u) = false := by
          rw [hidx _ hm]
          exact beq_eq_false_iff_ne.2 (Ne.symm hmu)
        simp [hmu, boardsOk, this, unchanged_self]
  · -- a dispatch
    have hjs : j < i.2.2.2 := by
      by_contra hjs
      simp only [conc, List.getElem?_map] at hj
      rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hjs)] at hj
      simp at hj
    simp only [conc, spots_getElem? hjs, Option.some.injEq] at hj
    have hfreeR : ∀ r ∈ R, recPhase r = 1 → recSpot r ≠ j := by
      intro r hr hp heq
      simp only [spotOf, Option.map_eq_none_iff, List.find?_eq_none] at hj
      exact hj r hr (by simp [hp, heq])
    have hvR : v < R.length := by omega
    have htr : recPhase R[v] = 0 := by
      simp only [conc, Finset.mem_filter, Finset.mem_univ, true_and] at hvt
      rwa [List.getD_eq_getElem _ _ hvR] at hvt
    have hiv := hidx v hvR
    simp only [recIdx] at hiv
    set r' : BusRec := (v, 1, j, recCap R[v], recColour R[v], recCap R[v])
    have hkeep : keeps R[v] r' = true := by simp [keeps, r', recIdx, recColour, recCap, hiv]
    obtain ⟨hS', heq⟩ := conc_dispatch (p := p) (r' := r') hlen hS hvR htr hjs hfreeR rfl rfl
    refine ⟨false, v, j, p, R.set v r', ?_, recsOk_set hR hvR hkeep, hS', recBounds_set hB ?_,
      hv, hjs, hpQ, fun t t' b' u' j' => ?_⟩
    · have hc : (recColour r', recSeats r') = i.1.get ⟨v, hv⟩ := by
        change (recColour R[v], recCap R[v]) = i.1[v]
        rw [(hspec v hvR hv).2.1, (hspec v hvR hv).2.2]
      rw [heq, hc]
      rfl
    · simp only [r', recPhase, recSpot, recSeats, recCap]
      exact ⟨by omega, hjs.le, le_rfl⟩
    · simp only [moveOk, stBus, stBoard, stBoarded, stRecs, stSpot, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.length_set, true_and, and_true]
      refine ⟨decide_eq_true hv, ⟨⟨⟨?_, ?_⟩, decide_eq_true hjs⟩, ?_⟩,
        (all_zip_spec _ R _ (by simp)).2 fun m hm => ?_⟩
      · rw [Bool.not_eq_true', Bool.and_eq_false_iff]
        by_contra hcon
        simp only [not_or, Bool.not_eq_false, List.any_eq_true, Bool.and_eq_true,
          beq_iff_eq] at hcon
        obtain ⟨hp, r, hr, hr1, hrx⟩ := hcon
        have hp := of_decide_eq_true hp
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hr
        refine hnc ⟨i.2.2.1[p], i.2.2.1.drop (p + 1), ?_, recSpot R[m], recSeats R[m], ?_⟩
        · simp only [conc, List.drop_eq_getElem_cons hp]
        · simp only [conc]
          rw [spots_getElem? (hS.1 _ hr hr1), spotOf_eq_some hS hm hr1, hrx,
            List.getD_eq_getElem _ _ hp]
      · refine List.all_eq_true.2 fun r hr => ?_
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hr
        rw [hidx _ hm]
        by_cases hm0 : recPhase R[m] = 0
        · have hmt : (⟨m, by omega⟩ : Fin i.1.length) ∈ (conc i p R).1 := by
            simp only [conc, Finset.mem_filter, Finset.mem_univ, true_and]
            rwa [List.getD_eq_getElem _ _ hm]
          have hnb := hfree _ hmt
          simp only [Blocks] at hnb
          simp [hm0, hnb]
        · simp [hm0]
      · refine List.all_eq_true.2 fun r hr => ?_
        by_cases h1 : recPhase r = 1
        · simp [h1, hfreeR r hr h1]
        · simp [h1]
      · rw [List.getElem_set]
        by_cases hmu : v = m
        · subst hmu
          have hr'phase : recPhase r' = 1 := rfl
          have hr'spot : recSpot r' = j := rfl
          have hr'seats : recSeats r' = recCap R[v] := rfl
          simp [dispatchesOk, hidx _ hm, hkeep, htr, hr'phase, hr'spot, hr'seats]
        · have : (recIdx R[m] == v) = false := by
            rw [hidx _ hm]; exact beq_eq_false_iff_ne.2 (Ne.symm hmu)
          simp [hmu, dispatchesOk, this, unchanged_self]

/-- Buses in traffic plus passengers still queued: every move lowers it by one. -/
private def potential {i : BusOutInstance} (c : State i) : ℕ := c.1.card + c.2.1.length

private theorem potential_step {i : BusOutInstance} {c c' : State i} (h : Step i c c') :
    potential c' + 1 = potential c := by
  rcases h with ⟨x, q, j, k, hq, -, rfl⟩ | ⟨-, u, hu, -, j, -, rfl⟩
  · simp [potential, hq]
    omega
  · have := Finset.card_pos.2 ⟨u, hu⟩
    simp only [potential, Finset.card_erase_of_mem hu]
    omega

/-- Records as in `step_lift` (`recsOk`, `SpotsOk`, `RecBounds`, and `p` at most the number of
passengers) that stand for the empty configuration form a final state: every passenger has boarded
and every record is in phase `2`. -/
private theorem final_of_conc {i : BusOutInstance} {p : ℕ} {R : List BusRec}
    (hR : recsOk i.1 R = true) (hS : SpotsOk i.2.2.2 R) (hB : RecBounds i.2.2.2 R)
    (hp : p ≤ i.2.2.1.length) (h : conc i p R = (∅, [], List.replicate i.2.2.2 none)) :
    p = i.2.2.1.length ∧ ∀ r ∈ R, recPhase r = 2 := by
  have hlen := (recsOk_spec hR).1
  simp only [conc, Prod.mk.injEq, List.drop_eq_nil_iff] at h
  obtain ⟨htr, hq, hsp⟩ := h
  refine ⟨by omega, fun r hr => ?_⟩
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hr
  have h2 := (hB _ hr).1
  have h0 : recPhase R[m] ≠ 0 := by
    intro h0
    have : (⟨m, by omega⟩ : Fin i.1.length) ∈
        (Finset.univ.filter fun v : Fin i.1.length => recPhase (R.getD v default) = 0) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [List.getD_eq_getElem _ _ hm]
    rw [htr] at this
    exact Finset.notMem_empty _ this
  have h1 : recPhase R[m] ≠ 1 := by
    intro h1
    have hj := hS.1 _ hr h1
    have := congrArg (·[recSpot R[m]]?) hsp
    simp only [spots_getElem? hj, spotOf_eq_some hS hm h1, List.getElem?_replicate, hj,
      ↓reduceIte, Option.some.injEq, reduceCtorEq] at this
  omega

/-- The states `L` form a checked run from position `t`: consecutive positions, records in
order and in bounds, each recorded move checked against the next state, and a final last state. -/
private def RunFrom (i : BusOutInstance) (t : ℕ) (L : List RunSt) : Prop :=
  (∀ k (hk : k < L.length), stPos L[k] = t + k ∧ recsOk i.1 (stRecs L[k]) = true ∧
      RecBounds i.2.2.2 (stRecs L[k]) ∧ stBoarded L[k] ≤ i.2.2.1.length ∧
      stBus L[k] ≤ i.1.length ∧ stSpot L[k] ≤ i.2.2.2) ∧
    (∀ k (hk : k + 1 < L.length), moveOk i L[k] L[k + 1] = true) ∧
    ∃ h : L ≠ [], isFinal i (L.getLast h) = true

/-- An emptying run of the game lifts to a checked run of states, from any records as in
`step_lift` (`recsOk`, `SpotsOk`, `RecBounds`, and at most as many boardings as passengers) that
stand for its first configuration. The move fields of the last state are placeholders. -/
private theorem run_lift {i : BusOutInstance} {c : State i}
    (h : Relation.ReflTransGen (Step i) c (∅, [], List.replicate i.2.2.2 none)) :
    ∀ (t p : ℕ) (R : List BusRec), conc i p R = c → recsOk i.1 R = true → SpotsOk i.2.2.2 R →
      RecBounds i.2.2.2 R → p ≤ i.2.2.1.length →
      ∃ L : List RunSt, RunFrom i t L ∧ (∃ b u j, L.headD default = (t, p, R, b, u, j)) ∧
        L.length = potential c + 1 := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro t p R hc hR hS hB hp
    obtain ⟨hpf, hph⟩ := final_of_conc hR hS hB hp hc
    refine ⟨[(t, p, R, true, 0, 0)], ⟨fun k hk => ?_, fun k hk => by simp at hk, by simp, ?_⟩,
      ⟨true, 0, 0, rfl⟩, ?_⟩
    · obtain rfl : k = 0 := by simpa using hk
      exact ⟨rfl, hR, hB, hp, Nat.zero_le _, Nat.zero_le _⟩
    · simp only [isFinal, stBoarded, stRecs, List.getLast_singleton, hpf, decide_true,
        Bool.true_and, List.all_eq_true, beq_iff_eq]
      exact hph
    · simp [potential]
  | head hstep hrest ih =>
    intro t p R hc hR hS hB hp
    subst hc
    obtain ⟨b, u, j, p', R', hc', hR', hS', hB', hu, hj, hp', hmove⟩ :=
      step_lift hR hS hB hp hstep
    obtain ⟨L, ⟨hL₁, hL₂, hne, hfin⟩, ⟨b', u', j', hhead⟩, hlen⟩ := ih (t + 1) p' R' hc' hR' hS'
      hB' hp'
    refine ⟨(t, p, R, b, u, j) :: L, ⟨fun k hk => ?_, fun k hk => ?_, by simp, ?_⟩,
      ⟨b, u, j, rfl⟩, ?_⟩
    · cases k with
      | zero => exact ⟨rfl, hR, hB, hp, hu.le, hj.le⟩
      | succ k =>
        obtain ⟨h₁, h₂⟩ := hL₁ k (by simpa using hk)
        exact ⟨by simp only [List.getElem_cons_succ]; rw [h₁]; omega, h₂⟩
    · cases k with
      | zero =>
        have hL0 : L[0]'(by simpa using hk) = (t + 1, p', R', b', u', j') := by
          rw [← hhead]
          cases L with
          | nil => exact absurd rfl hne
          | cons S L => rfl
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, hL0]
        exact hmove t (t + 1) b' u' j'
      | succ k =>
        simpa using hL₂ k (by simpa using hk)
    · rwa [List.getLast_cons hne]
    · rw [List.length_cons, hlen, ← potential_step hstep]

/-- The records of the first state: every bus in traffic. -/
private def startRecs (B : List (ℕ × ℕ)) : List BusRec :=
  B.mapIdx fun v b => (v, 0, 0, 0, b.1, b.2)

private theorem startRecs_spec (B : List (ℕ × ℕ)) :
    recsOk B (startRecs B) = true ∧
      ∀ r ∈ startRecs B, recPhase r = 0 ∧ recSpot r = 0 ∧ recSeats r = 0 := by
  refine ⟨recsOk_of_spec (by simp [startRecs]) fun k hk hk' => ?_, fun r hr => ?_⟩
  · simp [startRecs, recIdx, recColour, recCap]
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
    simp [startRecs, recPhase, recSpot, recSeats]

/-- **Completeness.** A well-formed solvable instance has a checked run of `n + |Q| + 1`
states. -/
private theorem exists_run {i : BusOutInstance} (hwf : WellFormed i) (hf : BusOutFeasible i) :
    ∃ L : List RunSt, check i L = true ∧ RunFrom i 0 L ∧
      L.length = i.1.length + i.2.2.1.length + 1 := by
  obtain ⟨hRs, hph⟩ := startRecs_spec i.1
  have hc : conc i 0 (startRecs i.1) = (Finset.univ, i.2.2.1, List.replicate i.2.2.2 none) :=
    conc_start (recsOk_spec hRs).1 fun r hr => (hph r hr).1
  obtain ⟨L, hrun, ⟨b, u, j, hhead⟩, hlen⟩ := run_lift hf 0 0 (startRecs i.1) hc hRs
    ⟨fun r hr h1 => by simp [(hph r hr).1] at h1, fun a b ha hb h1 => by
      simp [(hph _ (List.getElem_mem ha)).1] at h1⟩
    (fun r hr => by simp [(hph r hr).1, (hph r hr).2.1, (hph r hr).2.2]) (Nat.zero_le _)
  refine ⟨L, ?_, hrun, by simp [hlen, potential]⟩
  obtain ⟨hL₁, hL₂, hne, hfin⟩ := hrun
  simp only [check, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, hwf.2.2.2.1⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact List.all_eq_true.2 fun e he => by simpa using hwf.1 e he
  · exact List.all_eq_true.2 fun b hb => by simpa using hwf.2.2.1 b hb
  · rw [hhead]
    simp only [isStart, stPos, stBoarded, stRecs, beq_self_eq_true, Bool.true_and,
      List.all_eq_true, beq_iff_eq]
    exact fun r hr => (hph r hr).1
  · exact List.any_eq_true.2 ⟨_, List.getLast_mem hne, hfin⟩
  · exact List.all_eq_true.2 fun S hS => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hS
      exact (hL₁ k hk).2.1
  · refine List.all_eq_true.2 fun S hS => ?_
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hS
    by_cases hk1 : k + 1 < L.length
    · have hpos := (hL₁ k hk).1
      have hpos' := (hL₁ (k + 1) hk1).1
      simp only [zero_add] at hpos hpos'
      rw [hpos, List.getD_eq_getElem _ _ hk1]
      simp [hk1, hpos', hL₂ k hk1]
    · obtain rfl : k = L.length - 1 := by omega
      rw [← List.getLast_eq_getElem hne, hfin]
      rfl

/-! ### Verification on the encodings -/

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open BanksWinner (natEqRaw arcRaw)

/-- The frame of a tuple's encoding after `k` earlier fields. -/
private def nthF (k : ℕ) (w : List Bool) : List Bool := firstFrame (afterFrame^[k] w)

/-- The last field of a tuple's encoding, after `k` earlier fields. -/
private def restF (k : ℕ) (w : List Bool) : List Bool := afterFrame^[k] w

/-- The binary encoding of the successor of the number a payload denotes. -/
private def incN (a : List Bool) : List Bool := encodeNat (decodeNat a + 1)

private theorem decode_incN (a : List Bool) : decodeNat (incN a) = decodeNat a + 1 :=
  Computability.decode_encodeNat _

private theorem rec_fields {w : List Bool} {r : BusRec} (h : bitDecode (α := BusRec) w = some r) :
    decodeNat (nthF 0 w) = recIdx r ∧ decodeNat (nthF 1 w) = recPhase r ∧
      decodeNat (nthF 2 w) = recSpot r ∧ decodeNat (nthF 3 w) = recSeats r ∧
      decodeNat (nthF 4 w) = recColour r ∧ decodeNat (restF 5 w) = recCap r := by
  obtain ⟨a, b, c, d, e, f⟩ := r
  obtain ⟨h₀, h⟩ := decode_pair_fields h
  obtain ⟨h₁, h⟩ := decode_pair_fields h
  obtain ⟨h₂, h⟩ := decode_pair_fields h
  obtain ⟨h₃, h⟩ := decode_pair_fields h
  obtain ⟨h₄, h₅⟩ := decode_pair_fields h
  exact ⟨Option.some.inj h₀, Option.some.inj h₁, Option.some.inj h₂, Option.some.inj h₃,
    Option.some.inj h₄, Option.some.inj h₅⟩

private theorem st_fields {w : List Bool} {S : RunSt} (h : bitDecode (α := RunSt) w = some S) :
    decodeNat (nthF 0 w) = stPos S ∧ decodeNat (nthF 1 w) = stBoarded S ∧
      bitDecode (α := List BusRec) (nthF 2 w) = some (stRecs S) ∧
      (nthF 3 w).headD false = stBoard S ∧ decodeNat (nthF 4 w) = stBus S ∧
      decodeNat (restF 5 w) = stSpot S := by
  obtain ⟨a, b, c, d, e, f⟩ := S
  obtain ⟨h₀, h⟩ := decode_pair_fields h
  obtain ⟨h₁, h⟩ := decode_pair_fields h
  obtain ⟨h₂, h⟩ := decode_pair_fields h
  obtain ⟨h₃, h⟩ := decode_pair_fields h
  obtain ⟨h₄, h₅⟩ := decode_pair_fields h
  refine ⟨Option.some.inj h₀, Option.some.inj h₁, h₂, ?_, Option.some.inj h₄, Option.some.inj h₅⟩
  simp only [nthF, Function.iterate_succ_apply, Function.iterate_zero_apply] at h₃ ⊢
  simp [bool_eq_of_decode h₃, stBoard]

private theorem nthF_zero (a b : List Bool) : nthF 0 (delimit a ++ b) = a :=
  firstFrame_delimit a b

private theorem nthF_one (a b c : List Bool) : nthF 1 (delimit a ++ (delimit b ++ c)) = b := by
  simp only [nthF, Function.iterate_one, afterFrame_delimit, firstFrame_delimit]

private theorem restF_one (a b : List Bool) : restF 1 (delimit a ++ b) = b := by
  simp only [restF, Function.iterate_one, afterFrame_delimit]

private theorem restF_two (a b c : List Bool) : restF 2 (delimit a ++ (delimit b ++ c)) = c := by
  simp only [restF, Function.iterate_succ_apply, Function.iterate_zero_apply, afterFrame_delimit]

/-- `keeps` on the encodings of two records. -/
private def keepsR (w w' : List Bool) : Bool :=
  natEqRaw (nthF 0 w) (nthF 0 w') && natEqRaw (nthF 4 w) (nthF 4 w') &&
    natEqRaw (restF 5 w) (restF 5 w')

/-- `unchanged` on the encodings of two records. -/
private def unchangedR (w w' : List Bool) : Bool :=
  keepsR w w' && natEqRaw (nthF 1 w) (nthF 1 w') && natEqRaw (nthF 2 w) (nthF 2 w') &&
    natEqRaw (nthF 3 w) (nthF 3 w')

/-- `boardsOk` on encodings, with the bus, the spot and the colour as
`delimit u ++ (delimit j ++ x)`. -/
private def boardsOkR (c w w' : List Bool) : Bool :=
  if natEqRaw (nthF 0 c) (nthF 0 w) then
    keepsR w w' && natEqRaw (encodeNat 1) (nthF 1 w) && natEqRaw (nthF 1 c) (nthF 2 w) &&
      natEqRaw (restF 2 c) (nthF 4 w) && natEqRaw (nthF 1 c) (nthF 2 w') &&
        natEqRaw (nthF 3 w) (incN (nthF 3 w')) &&
          if natEqRaw [] (nthF 3 w') then natEqRaw (encodeNat 2) (nthF 1 w')
          else natEqRaw (encodeNat 1) (nthF 1 w')
  else unchangedR w w'

/-- `dispatchesOk` on encodings, with the bus and the spot as `delimit u ++ j`. -/
private def dispatchesOkR (c w w' : List Bool) : Bool :=
  if natEqRaw (nthF 0 c) (nthF 0 w) then
    keepsR w w' && natEqRaw [] (nthF 1 w) && natEqRaw (encodeNat 1) (nthF 1 w') &&
      natEqRaw (restF 1 c) (nthF 2 w') && natEqRaw (restF 5 w) (nthF 3 w')
  else unchangedR w w'

private theorem keepsR_eq {w w' : List Bool} {r r' : BusRec}
    (hw : bitDecode (α := BusRec) w = some r) (hw' : bitDecode (α := BusRec) w' = some r') :
    keepsR w w' = keeps r r' := by
  obtain ⟨h₀, -, -, -, h₄, h₅⟩ := rec_fields hw
  obtain ⟨h₀', -, -, -, h₄', h₅'⟩ := rec_fields hw'
  simp only [keepsR, keeps, natEqRaw, h₀, h₄, h₅, h₀', h₄', h₅', beq_eq_decide]

private theorem unchangedR_eq {w w' : List Bool} {r r' : BusRec}
    (hw : bitDecode (α := BusRec) w = some r) (hw' : bitDecode (α := BusRec) w' = some r') :
    unchangedR w w' = unchanged r r' := by
  obtain ⟨-, h₁, h₂, h₃, -⟩ := rec_fields hw
  obtain ⟨-, h₁', h₂', h₃', -⟩ := rec_fields hw'
  simp only [unchangedR, unchanged, keepsR_eq hw hw', natEqRaw, h₁, h₂, h₃, h₁', h₂', h₃',
    beq_eq_decide]

private theorem boardsOkR_eq (a b c : List Bool) {w w' : List Bool} {r r' : BusRec}
    (hw : bitDecode (α := BusRec) w = some r) (hw' : bitDecode (α := BusRec) w' = some r') :
    boardsOkR (delimit a ++ (delimit b ++ c)) w w' =
      boardsOk (decodeNat a) (decodeNat b) (decodeNat c) r r' := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄, -⟩ := rec_fields hw
  obtain ⟨-, h₁', h₂', h₃', -⟩ := rec_fields hw'
  simp only [boardsOkR, boardsOk, keepsR_eq hw hw', unchangedR_eq hw hw', natEqRaw, nthF_zero,
    nthF_one, restF_two, Computability.decode_encodeNat, decode_incN, h₀, h₁, h₂, h₃, h₄, h₁', h₂',
    h₃', show decodeNat [] = 0 from rfl, beq_eq_decide]

private theorem dispatchesOkR_eq (a b : List Bool) {w w' : List Bool} {r r' : BusRec}
    (hw : bitDecode (α := BusRec) w = some r) (hw' : bitDecode (α := BusRec) w' = some r') :
    dispatchesOkR (delimit a ++ b) w w' = dispatchesOk (decodeNat a) (decodeNat b) r r' := by
  obtain ⟨h₀, h₁, -, -, -, h₅⟩ := rec_fields hw
  obtain ⟨-, h₁', h₂', h₃', -⟩ := rec_fields hw'
  simp only [dispatchesOkR, dispatchesOk, keepsR_eq hw hw', unchangedR_eq hw hw', natEqRaw,
    nthF_zero, restF_one, Computability.decode_encodeNat, h₀, h₁, h₅, h₁', h₂', h₃',
    show decodeNat [] = 0 from rfl, beq_eq_decide]

/-- `recsOk` on the encodings of the bus labels and of the records. -/
private def recsOkR (B R : List Bool) : Bool :=
  all2 (fun _ w b => natEqRaw (firstFrame b) (nthF 4 w) && natEqRaw (afterFrame b) (restF 5 w))
      [] R B &&
    natEqRaw [] (nthF 0 (frameAt [] R)) &&
    allF (fun R w => !frameLt (incN (nthF 0 w)) R ||
      natEqRaw (incN (nthF 0 w)) (nthF 0 (frameAt (incN (nthF 0 w)) R))) R R

private theorem recsOkR_eq {B R : List Bool} {Bl : List (ℕ × ℕ)} {Rl : List BusRec}
    (hB : bitDecode (α := List (ℕ × ℕ)) B = some Bl)
    (hR : bitDecode (α := List BusRec) R = some Rl) : recsOkR B R = recsOk Bl Rl := by
  have h₁ : all2 (fun _ w b => natEqRaw (firstFrame b) (nthF 4 w) &&
      natEqRaw (afterFrame b) (restF 5 w)) [] R B = (decide (Rl.length = Bl.length) &&
        (Rl.zip Bl).all fun q => recColour q.1 == q.2.1 && recCap q.1 == q.2.2) :=
    all2_decode (Q := fun r b => recColour r == b.1 && recCap r == b.2) hR hB
      fun x y a b hx hy => by
      obtain ⟨-, -, -, -, h₄, h₅⟩ := rec_fields hx
      simp only [natEqRaw, h₄, h₅, Option.some.inj (decode_pair_fields hy).1,
        Option.some.inj (decode_pair_fields hy).2, beq_eq_decide]
  have h₂ : natEqRaw [] (nthF 0 (frameAt [] R)) = (recIdx (Rl.headD default) == 0) := by
    cases Rl with
    | nil =>
      obtain ⟨bs, rfl, hf⟩ := ResourceConstrainedScheduling.blocks_of_decode hR
      cases hf
      rfl
    | cons r Rl =>
      rw [natEqRaw, (rec_fields (frameAt_decode hR (j := []) (Nat.succ_pos _))).1, beq_eq_decide]
      rfl
  have h₃ : allF (fun R w => !frameLt (incN (nthF 0 w)) R ||
      natEqRaw (incN (nthF 0 w)) (nthF 0 (frameAt (incN (nthF 0 w)) R))) R R =
        Rl.all fun r => !decide (recIdx r + 1 < Rl.length) ||
          recIdx (Rl.getD (recIdx r + 1) default) == recIdx r + 1 :=
    allF_decode (Q := fun r => !decide (recIdx r + 1 < Rl.length) ||
        recIdx (Rl.getD (recIdx r + 1) default) == recIdx r + 1) hR fun w r hw => by
      have h₀ := (rec_fields hw).1
      rw [frameLt_decode hR, decode_incN, h₀]
      by_cases hlt : recIdx r + 1 < Rl.length
      · have hd := frameAt_decode hR (j := incN (nthF 0 w)) (by rw [decode_incN, h₀]; exact hlt)
        simp only [decode_incN, h₀] at hd
        rw [natEqRaw, (rec_fields hd).1]
        simp only [decode_incN, h₀, List.getD_eq_getElem _ _ hlt, beq_eq_decide]
      · simp [hlt]
  rw [recsOkR, recsOk, h₁, h₂, h₃]

private theorem inst_fields {x : List Bool} {i : BusOutInstance}
    (h : bitDecode (α := BusOutInstance) x = some i) :
    bitDecode (α := List (ℕ × ℕ)) (nthF 0 x) = some i.1 ∧
      bitDecode (α := List (ℕ × ℕ)) (nthF 1 x) = some i.2.1 ∧
        bitDecode (α := List ℕ) (nthF 2 x) = some i.2.2.1 ∧ decodeNat (restF 3 x) = i.2.2.2 := by
  obtain ⟨B, E, Q, s⟩ := i
  obtain ⟨h₀, h⟩ := decode_pair_fields h
  obtain ⟨h₁, h⟩ := decode_pair_fields h
  obtain ⟨h₂, h₃⟩ := decode_pair_fields h
  exact ⟨h₀, h₁, h₂, Option.some.inj h₃⟩

/-- `moveOk` on the encodings of the instance and of two states. -/
private def moveOkR (x S S' : List Bool) : Bool :=
  frameLt (nthF 4 S) (nthF 0 x) &&
    if (nthF 3 S).headD false then
      frameLt (nthF 1 S) (nthF 2 x) && natEqRaw (incN (nthF 1 S)) (nthF 1 S') &&
        all2 boardsOkR (delimit (nthF 4 S) ++ (delimit (restF 5 S) ++
          frameAt (nthF 1 S) (nthF 2 x))) (nthF 2 S) (nthF 2 S')
    else
      !(frameLt (nthF 1 S) (nthF 2 x) && anyF (fun c w => natEqRaw (encodeNat 1) (nthF 1 w) &&
          natEqRaw c (nthF 4 w)) (frameAt (nthF 1 S) (nthF 2 x)) (nthF 2 S)) &&
        allF (fun c w => !natEqRaw [] (nthF 1 w) || !arcRaw (restF 1 c) (nthF 0 c) (nthF 0 w))
          (delimit (nthF 4 S) ++ nthF 1 x) (nthF 2 S) &&
        decide (decodeNat (restF 5 S) < decodeNat (restF 3 x)) &&
        allF (fun c w => !natEqRaw (encodeNat 1) (nthF 1 w) || !natEqRaw c (nthF 2 w))
          (restF 5 S) (nthF 2 S) &&
        natEqRaw (nthF 1 S) (nthF 1 S') &&
        all2 dispatchesOkR (delimit (nthF 4 S) ++ restF 5 S) (nthF 2 S) (nthF 2 S')

private theorem moveOkR_eq {x w w' : List Bool} {i : BusOutInstance} {S S' : RunSt}
    (hx : bitDecode (α := BusOutInstance) x = some i) (hw : bitDecode (α := RunSt) w = some S)
    (hw' : bitDecode (α := RunSt) w' = some S') : moveOkR x w w' = moveOk i S S' := by
  obtain ⟨hB, hE, hQ, hs⟩ := inst_fields hx
  obtain ⟨-, hp, hR, hb, hu, hj⟩ := st_fields hw
  obtain ⟨-, hp', hR', -⟩ := st_fields hw'
  have hx₀ := ThreeColorabilityC6Free.decodeNat_frameAt hQ (nthF 1 w)
  rw [hp] at hx₀
  have hboard := all2_decode (P := boardsOkR)
    (Q := boardsOk (stBus S) (stSpot S) (i.2.2.1.getD (stBoarded S) 0))
    (c := delimit (nthF 4 w) ++ (delimit (restF 5 w) ++ frameAt (nthF 1 w) (nthF 2 x))) hR hR'
    fun _ _ _ _ ha hb' => by rw [boardsOkR_eq _ _ _ ha hb', hu, hj, hx₀]
  have hdisp := all2_decode (P := dispatchesOkR) (Q := dispatchesOk (stBus S) (stSpot S))
    (c := delimit (nthF 4 w) ++ restF 5 w) hR hR'
    fun _ _ _ _ ha hb' => by rw [dispatchesOkR_eq _ _ ha hb', hu, hj]
  have hany : anyF (fun c w => natEqRaw (encodeNat 1) (nthF 1 w) && natEqRaw c (nthF 4 w))
      (frameAt (nthF 1 w) (nthF 2 x)) (nthF 2 w) = (stRecs S).any fun r =>
        recPhase r == 1 && recColour r == i.2.2.1.getD (stBoarded S) 0 :=
    anyF_decode (Q := fun r => recPhase r == 1 && recColour r == i.2.2.1.getD (stBoarded S) 0) hR
      fun _ r hr => by
        obtain ⟨-, h₁, -, -, h₄, -⟩ := rec_fields hr
        simp only [natEqRaw, h₁, h₄, hx₀, Computability.decode_encodeNat, beq_eq_decide]
  have hblock : allF (fun c w => !natEqRaw [] (nthF 1 w) ||
      !arcRaw (restF 1 c) (nthF 0 c) (nthF 0 w)) (delimit (nthF 4 w) ++ nthF 1 x) (nthF 2 w) =
      (stRecs S).all fun r =>
        recPhase r != 0 || !i.2.1.contains (stBus S, recIdx r) :=
    allF_decode (Q := fun r => recPhase r != 0 || !i.2.1.contains (stBus S, recIdx r)) hR
      fun _ r hr => by
        obtain ⟨h₀, h₁, -⟩ := rec_fields hr
        simp only [natEqRaw, nthF_zero, restF_one, BanksWinner.arcRaw_eq hE, h₀, h₁, hu,
          show decodeNat [] = 0 from rfl, bne, beq_eq_decide]
  have hfree : allF (fun c w => !natEqRaw (encodeNat 1) (nthF 1 w) || !natEqRaw c (nthF 2 w))
      (restF 5 w) (nthF 2 w) = (stRecs S).all fun r => recPhase r != 1 || recSpot r != stSpot S :=
    allF_decode (Q := fun r => recPhase r != 1 || recSpot r != stSpot S) hR fun _ r hr => by
      obtain ⟨-, h₁, h₂, -⟩ := rec_fields hr
      simp only [natEqRaw, h₁, h₂, hj, Computability.decode_encodeNat, bne, beq_eq_decide]
  have hpp : natEqRaw (nthF 1 w) (nthF 1 w') = (stBoarded S' == stBoarded S) := by
    rw [natEqRaw, hp, hp', beq_eq_decide]
  have hpp' : natEqRaw (incN (nthF 1 w)) (nthF 1 w') = (stBoarded S' == stBoarded S + 1) := by
    rw [natEqRaw, decode_incN, hp, hp', beq_eq_decide]
  rw [moveOkR, moveOk, frameLt_decode hB, hu, hb]
  cases stBoard S
  · simp only [Bool.false_eq_true, ↓reduceIte, frameLt_decode hQ, hp, hany, hblock, hs, hj, hfree,
      hpp, hdisp]
  · simp only [↓reduceIte, frameLt_decode hQ, hp, hpp', hboard]

/-- `isFinal` on the encodings of the queue and of a state. -/
private def isFinalR (Q w : List Bool) : Bool :=
  frameCountEq (nthF 1 w) Q && allF (fun _ v => natEqRaw (encodeNat 2) (nthF 1 v)) [] (nthF 2 w)

private theorem isFinalR_eq {x w : List Bool} {i : BusOutInstance} {S : RunSt}
    (hx : bitDecode (α := BusOutInstance) x = some i) (hw : bitDecode (α := RunSt) w = some S) :
    isFinalR (nthF 2 x) w = isFinal i S := by
  obtain ⟨-, -, hQ, -⟩ := inst_fields hx
  obtain ⟨-, hp, hR, -⟩ := st_fields hw
  rw [isFinalR, isFinal, frameCountEq_decode hQ, hp,
    allF_decode (Q := fun r => recPhase r == 2) hR fun _ r hr => by
      rw [natEqRaw, (rec_fields hr).2.1, Computability.decode_encodeNat, beq_eq_decide]]

/-- `isStart` on the encoding of a state. -/
private def isStartR (w : List Bool) : Bool :=
  natEqRaw [] (nthF 0 w) && natEqRaw [] (nthF 1 w) &&
    allF (fun _ v => natEqRaw [] (nthF 1 v)) [] (nthF 2 w)

private theorem isStartR_eq {w : List Bool} {S : RunSt} (hw : bitDecode (α := RunSt) w = some S) :
    isStartR w = isStart S := by
  obtain ⟨h₀, hp, hR, -⟩ := st_fields hw
  rw [isStartR, isStart, natEqRaw, natEqRaw, h₀, hp,
    allF_decode (Q := fun r => recPhase r == 0) hR fun _ r hr => by
      rw [natEqRaw, (rec_fields hr).2.1, beq_eq_decide]; rfl]
  simp only [beq_eq_decide]
  rfl

/-- `check` on the encodings of the instance and of the certificate. -/
private def checkR (x w : List Bool) : Bool :=
  allF (fun B e => frameLt (firstFrame e) B && frameLt (afterFrame e) B) (nthF 0 x) (nthF 1 x) &&
    allF (fun _ b => decide (0 < decodeNat (afterFrame b))) [] (nthF 0 x) &&
    decide (0 < decodeNat (restF 3 x)) && isStartR (frameAt [] w) && anyF isFinalR (nthF 2 x) w &&
    allF (fun B v => recsOkR B (nthF 2 v)) (nthF 0 x) w &&
    allF (fun c v => isFinalR (nthF 2 (firstFrame c)) v ||
      (frameLt (incN (nthF 0 v)) (afterFrame c) &&
        natEqRaw (incN (nthF 0 v)) (nthF 0 (frameAt (incN (nthF 0 v)) (afterFrame c))) &&
          moveOkR (firstFrame c) v (frameAt (incN (nthF 0 v)) (afterFrame c)))) (delimit x ++ w) w

private theorem checkR_eq {x w : List Bool} {i : BusOutInstance} {c : List RunSt}
    (hx : bitDecode (α := BusOutInstance) x = some i)
    (hw : bitDecode (α := List RunSt) w = some c) : checkR x w = check i c := by
  obtain ⟨hB, hE, hQ, hs⟩ := inst_fields hx
  have h₁ : allF (fun B e => frameLt (firstFrame e) B && frameLt (afterFrame e) B) (nthF 0 x)
      (nthF 1 x) = i.2.1.all fun e => decide (e.1 < i.1.length) && decide (e.2 < i.1.length) :=
    allF_decode (Q := fun e => decide (e.1 < i.1.length) && decide (e.2 < i.1.length)) hE
      fun _ e he => by
        rw [frameLt_decode hB, frameLt_decode hB, Option.some.inj (decode_pair_fields he).1,
          Option.some.inj (decode_pair_fields he).2]
  have h₂ : allF (fun _ b => decide (0 < decodeNat (afterFrame b))) [] (nthF 0 x) =
      i.1.all fun b => decide (0 < b.2) :=
    allF_decode (Q := fun b => decide (0 < b.2)) hB fun _ b hb => by
      rw [Option.some.inj (decode_pair_fields hb).2]
  have h₃ : isStartR (frameAt [] w) = isStart (c.headD default) := by
    cases c with
    | nil =>
      obtain ⟨bs, rfl, hf⟩ := ResourceConstrainedScheduling.blocks_of_decode hw
      cases hf
      rfl
    | cons S c => exact isStartR_eq (frameAt_decode hw (j := []) (Nat.succ_pos _))
  have h₄ : anyF isFinalR (nthF 2 x) w = c.any (isFinal i) :=
    anyF_decode (Q := isFinal i) hw fun _ S hS => isFinalR_eq hx hS
  have h₅ : allF (fun B v => recsOkR B (nthF 2 v)) (nthF 0 x) w =
      c.all fun S => recsOk i.1 (stRecs S) :=
    allF_decode (Q := fun S => recsOk i.1 (stRecs S)) hw fun _ S hS =>
      recsOkR_eq hB (st_fields hS).2.2.1
  have h₆ : allF (fun c v => isFinalR (nthF 2 (firstFrame c)) v ||
      (frameLt (incN (nthF 0 v)) (afterFrame c) &&
        natEqRaw (incN (nthF 0 v)) (nthF 0 (frameAt (incN (nthF 0 v)) (afterFrame c))) &&
          moveOkR (firstFrame c) v (frameAt (incN (nthF 0 v)) (afterFrame c)))) (delimit x ++ w) w =
      c.all fun S => isFinal i S || (decide (stPos S + 1 < c.length) &&
        stPos (c.getD (stPos S + 1) default) == stPos S + 1 &&
          moveOk i S (c.getD (stPos S + 1) default)) :=
    allF_decode (Q := fun S => isFinal i S || (decide (stPos S + 1 < c.length) &&
        stPos (c.getD (stPos S + 1) default) == stPos S + 1 &&
          moveOk i S (c.getD (stPos S + 1) default))) hw fun v S hS => by
      have ht := (st_fields hS).1
      simp only [firstFrame_delimit, afterFrame_delimit, isFinalR_eq hx hS, frameLt_decode hw,
        decode_incN, ht]
      by_cases hlt : stPos S + 1 < c.length
      · have hd := frameAt_decode hw (j := incN (nthF 0 v)) (by rw [decode_incN, ht]; exact hlt)
        simp only [decode_incN, ht] at hd
        rw [natEqRaw, (st_fields hd).1, moveOkR_eq hx hS hd, List.getD_eq_getElem _ _ hlt]
        simp only [decode_incN, ht, beq_eq_decide]
      · simp [hlt]
  rw [checkR, check, h₁, h₂, hs, h₃, h₄, h₅, h₆]

/-- The verifier: the check on the encodings, for an instance and a certificate that decode. -/
private def verify (q : List Bool × List Bool) : Bool :=
  checkR q.1 q.2 &&
    ((bitDecode (α := List RunSt) q.2).isSome && (bitDecode (α := BusOutInstance) q.1).isSome)

/-! ### Running time -/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

section Poly

variable {a b c : List Bool → List Bool}

private theorem polyIter (k : ℕ) : ∀ {a : List Bool → List Bool}, IsPolyTime a →
    IsPolyTime fun s => afterFrame^[k] (a s) := by
  induction k with
  | zero =>
    intro a ha
    simpa using ha
  | succ k ih =>
    intro a ha
    exact ih (ha.comp polyAfterFrame)

private theorem polyNthF (k : ℕ) (ha : IsPolyTime a) : IsPolyTime fun s => nthF k (a s) :=
  (polyIter k ha).comp polyFirstFrame

private theorem polyRestF (k : ℕ) (ha : IsPolyTime a) : IsPolyTime fun s => restF k (a s) :=
  polyIter k ha

private theorem polyIncN (ha : IsPolyTime a) : IsPolyTime fun s => incN (a s) := by
  have h := polyEncodeAdd ha (polyConst (encodeNat 1))
  simp only [Computability.decode_encodeNat] at h
  exact h

private theorem polyKeepsR (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => keepsR (a s) (b s) :=
  combine Bool.and (combine Bool.and (polyNatEq (polyNthF 0 hb) (polyNthF 0 ha))
    (polyNatEq (polyNthF 4 hb) (polyNthF 4 ha))) (polyNatEq (polyRestF 5 hb) (polyRestF 5 ha))

private theorem polyUnchangedR (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => unchangedR (a s) (b s) :=
  combine Bool.and (combine Bool.and (combine Bool.and (polyKeepsR ha hb)
    (polyNatEq (polyNthF 1 hb) (polyNthF 1 ha))) (polyNatEq (polyNthF 2 hb) (polyNthF 2 ha)))
      (polyNatEq (polyNthF 3 hb) (polyNthF 3 ha))

private theorem polyBoardsOkR (hc : IsPolyTime c) (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => boardsOkR (c s) (a s) (b s) := by
  have one := polyConst (encodeNat 1)
  have two := polyConst (encodeNat 2)
  exact polyIteB (polyNatEq (polyNthF 0 ha) (polyNthF 0 hc))
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and (polyKeepsR ha hb) (polyNatEq (polyNthF 1 ha) one))
        (polyNatEq (polyNthF 2 ha) (polyNthF 1 hc))) (polyNatEq (polyNthF 4 ha) (polyRestF 2 hc)))
          (polyNatEq (polyNthF 2 hb) (polyNthF 1 hc)))
            (polyNatEq (polyIncN (polyNthF 3 hb)) (polyNthF 3 ha)))
      (polyIteB (polyNatEq (polyNthF 3 hb) (polyConst [])) (polyNatEq (polyNthF 1 hb) two)
        (polyNatEq (polyNthF 1 hb) one)))
    (polyUnchangedR ha hb)

private theorem polyDispatchesOkR (hc : IsPolyTime c) (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => dispatchesOkR (c s) (a s) (b s) :=
  polyIteB (polyNatEq (polyNthF 0 ha) (polyNthF 0 hc))
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (polyKeepsR ha hb)
      (polyNatEq (polyNthF 1 ha) (polyConst [])))
        (polyNatEq (polyNthF 1 hb) (polyConst (encodeNat 1))))
          (polyNatEq (polyNthF 2 hb) (polyRestF 1 hc)))
            (polyNatEq (polyNthF 3 hb) (polyRestF 5 ha)))
    (polyUnchangedR ha hb)

private theorem polyRecsOkR (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => recsOkR (a s) (b s) := by
  have p₂ := polyAfterFrame.comp polyFirstFrame
  have p₃ := polyAfterFrame.comp polyAfterFrame
  have zip := polyAll2 (P := fun _ w b => natEqRaw (firstFrame b) (nthF 4 w) &&
      natEqRaw (afterFrame b) (restF 5 w))
    (combine Bool.and (polyNatEq (polyNthF 4 p₂) (p₃.comp polyFirstFrame))
      (polyNatEq (polyRestF 5 p₂) (p₃.comp polyAfterFrame))) (polyConst []) hb ha
  have idx := polyNthF 0 polyAfterFrame
  have next := polyAllF (P := fun R w => !frameLt (incN (nthF 0 w)) R ||
      natEqRaw (incN (nthF 0 w)) (nthF 0 (frameAt (incN (nthF 0 w)) R)))
    (combine Bool.or (polyNotB (polyFrameLt (polyIncN idx) polyFirstFrame))
      (polyNatEq (polyNthF 0 (polyFrameAt (polyIncN idx) polyFirstFrame)) (polyIncN idx))) hb hb
  exact combine Bool.and (combine Bool.and zip
    (polyNatEq (polyNthF 0 (polyFrameAt (polyConst []) hb)) (polyConst []))) next

private theorem polyMoveOkR (hx : IsPolyTime a) (hS : IsPolyTime b) (hS' : IsPolyTime c) :
    IsPolyTime fun s => moveOkR (a s) (b s) (c s) := by
  have p₁ := polyFirstFrame
  have p₂ := polyAfterFrame.comp polyFirstFrame
  have p₃ := polyAfterFrame.comp polyAfterFrame
  have p := polyNthF 1 hS
  have Q := polyNthF 2 hx
  have R := polyNthF 2 hS
  have R' := polyNthF 2 hS'
  have u := polyNthF 4 hS
  have j := polyRestF 5 hS
  have xp := polyFrameAt p Q
  have board := combine Bool.and (combine Bool.and (polyFrameLt p Q)
      (polyNatEq (polyNthF 1 hS') (polyIncN p)))
    (polyAll2 (polyBoardsOkR p₁ p₂ p₃) (polyPack u (polyPack j xp)) R R')
  have guard := polyNotB (combine Bool.and (polyFrameLt p Q)
    (polyAnyF (P := fun c w => natEqRaw (encodeNat 1) (nthF 1 w) && natEqRaw c (nthF 4 w))
      (combine Bool.and (polyNatEq (polyNthF 1 polyAfterFrame) (polyConst _))
        (polyNatEq (polyNthF 4 polyAfterFrame) polyFirstFrame)) xp R))
  have block := polyAllF (P := fun c w => !natEqRaw [] (nthF 1 w) ||
      !arcRaw (restF 1 c) (nthF 0 c) (nthF 0 w))
    (combine Bool.or (polyNotB (polyNatEq (polyNthF 1 polyAfterFrame) (polyConst [])))
      (polyNotB (BanksWinner.polyArcRaw (polyRestF 1 polyFirstFrame) (polyNthF 0 polyFirstFrame)
        (polyNthF 0 polyAfterFrame)))) (polyPack u (polyNthF 1 hx)) R
  have free := polyAllF (P := fun c w => !natEqRaw (encodeNat 1) (nthF 1 w) ||
      !natEqRaw c (nthF 2 w))
    (combine Bool.or (polyNotB (polyNatEq (polyNthF 1 polyAfterFrame) (polyConst _)))
      (polyNotB (polyNatEq (polyNthF 2 polyAfterFrame) polyFirstFrame))) j R
  have disp := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and guard block) (polyNatLt j (polyRestF 3 hx))) free)
      (polyNatEq (polyNthF 1 hS') p))
    (polyAll2 (polyDispatchesOkR p₁ p₂ p₃) (polyPack u j) R R')
  exact combine Bool.and (polyFrameLt u (polyNthF 0 hx))
    (polyIteB (polyHead (polyNthF 3 hS)) board disp)

private theorem polyIsFinalR (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => isFinalR (a s) (b s) :=
  combine Bool.and (polyFrameCountEq (polyNthF 1 hb) ha)
    (polyAllF (P := fun _ v => natEqRaw (encodeNat 2) (nthF 1 v))
      (polyNatEq (polyNthF 1 polyAfterFrame) (polyConst _)) (polyConst []) (polyNthF 2 hb))

private theorem polyIsStartR (ha : IsPolyTime a) : IsPolyTime fun s => isStartR (a s) :=
  combine Bool.and (combine Bool.and (polyNatEq (polyNthF 0 ha) (polyConst []))
    (polyNatEq (polyNthF 1 ha) (polyConst [])))
    (polyAllF (P := fun _ v => natEqRaw [] (nthF 1 v))
      (polyNatEq (polyNthF 1 polyAfterFrame) (polyConst [])) (polyConst []) (polyNthF 2 ha))

private theorem polyCheckR (hx : IsPolyTime a) (hw : IsPolyTime b) :
    IsPolyTime fun s => checkR (a s) (b s) := by
  have B := polyNthF 0 hx
  have edges := polyAllF (P := fun B e => frameLt (firstFrame e) B && frameLt (afterFrame e) B)
    (combine Bool.and (polyFrameLt (polyAfterFrame.comp polyFirstFrame) polyFirstFrame)
      (polyFrameLt (polyAfterFrame.comp polyAfterFrame) polyFirstFrame)) B (polyNthF 1 hx)
  have caps := polyAllF (P := fun _ b => decide (0 < decodeNat (afterFrame b)))
    (polyNatLt (polyConst []) (polyAfterFrame.comp polyAfterFrame)) (polyConst []) B
  have fin := polyAnyF (polyIsFinalR polyFirstFrame polyAfterFrame) (polyNthF 2 hx) hw
  have recs := polyAllF (P := fun B v => recsOkR B (nthF 2 v))
    (polyRecsOkR polyFirstFrame (polyNthF 2 polyAfterFrame)) B hw
  have t := polyNthF 0 polyAfterFrame
  have W := polyFirstFrame.comp polyAfterFrame
  have nxt := polyFrameAt (polyIncN t) W
  have run := polyAllF (P := fun c v => isFinalR (nthF 2 (firstFrame c)) v ||
      (frameLt (incN (nthF 0 v)) (afterFrame c) &&
        natEqRaw (incN (nthF 0 v)) (nthF 0 (frameAt (incN (nthF 0 v)) (afterFrame c))) &&
          moveOkR (firstFrame c) v (frameAt (incN (nthF 0 v)) (afterFrame c))))
    (combine Bool.or (polyIsFinalR (polyNthF 2 (polyFirstFrame.comp polyFirstFrame)) polyAfterFrame)
      (combine Bool.and (combine Bool.and (polyFrameLt (polyIncN t) W)
        (polyNatEq (polyNthF 0 nxt) (polyIncN t)))
        (polyMoveOkR (polyFirstFrame.comp polyFirstFrame) polyAfterFrame nxt)))
    (polyPack hx hw) hw
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and edges caps) (polyNatLt (polyConst []) (polyRestF 3 hx)))
      (polyIsStartR (polyFrameAt (polyConst []) hw))) fin) recs) run

private theorem polyVerify : IsPolyTime verify := by
  have nat := polyDecodable_nat
  have recP : PolyDecodable BusRec := polyDecodable_prod nat (polyDecodable_prod nat
    (polyDecodable_prod nat (polyDecodable_prod nat (polyDecodable_prod nat nat))))
  have runP : PolyDecodable (List RunSt) := polyDecodable_list (polyDecodable_prod nat
    (polyDecodable_prod nat (polyDecodable_prod (polyDecodable_list recP)
      (polyDecodable_prod polyDecodable_bool (polyDecodable_prod nat nat)))))
  have labels := polyDecodable_list (polyDecodable_prod nat nat)
  have instP : PolyDecodable BusOutInstance := polyDecodable_prod labels
    (polyDecodable_prod labels (polyDecodable_prod (polyDecodable_list nat) nat))
  have bits : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have fst := polyFirstFrame.comp bits
  have snd := polyAfterFrame.comp bits
  refine polyFromRaw (combine Bool.and (polyCheckR fst snd)
    (combine Bool.and (runP _ snd) (instP _ fst))) fun ⟨p, q⟩ => ?_
  rw [show bitEncode (p, q) = delimit (bitEncode p) ++ bitEncode q from rfl]
  simp [StreamScan.unframeBits_encode, verify]

end Poly

/-! ### The size of the certificate -/

private theorem length_iter_le (k : ℕ) (w : List Bool) : (afterFrame^[k] w).length ≤ w.length := by
  induction k generalizing w with
  | zero => exact le_rfl
  | succ k ih => exact (ih _).trans (length_afterFrame_le w)

private theorem length_nthF_le (k : ℕ) (w : List Bool) : (nthF k w).length ≤ w.length :=
  have := length_frames (afterFrame^[k] w)
  (by omega : (firstFrame (afterFrame^[k] w)).length ≤ _).trans (length_iter_le k w)

/-- Every entry of a decoded list has a payload no longer than the list's. -/
private theorem payload_of_mem {α : Type} [BitstringEncoding α] {w : List Bool} {l : List α}
    (hw : bitDecode (α := List α) w = some l) {a : α} (ha : a ∈ l) :
    ∃ q, bitDecode (α := α) q = some a ∧ q.length ≤ w.length := by
  obtain ⟨bs, rfl, hf⟩ := ResourceConstrainedScheduling.blocks_of_decode hw
  clear hw
  induction hf with
  | nil => simp at ha
  | @cons b a' bs l hb _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨b, hb, by simp [length_delimit]; omega⟩
    · obtain ⟨q, hq, hql⟩ := ih ha
      exact ⟨q, hq, by simp only [List.map_cons, List.flatten_cons, List.length_append]; omega⟩

/-- A decoded instance has at most `|x|` buses and at most `|x|` passengers, and its number of
spots and the colour and capacity of each bus have at most `|x| + 1` bits. The edge endpoints and
the passenger colours are not bounded here. -/
private theorem inst_sizes {x : List Bool} {i : BusOutInstance}
    (hx : bitDecode (α := BusOutInstance) x = some i) :
    i.1.length ≤ x.length ∧ i.2.2.1.length ≤ x.length ∧ i.2.2.2.size ≤ x.length + 1 ∧
      ∀ b ∈ i.1, b.1.size ≤ x.length + 1 ∧ b.2.size ≤ x.length + 1 := by
  obtain ⟨hB, -, hQ, hs⟩ := inst_fields hx
  refine ⟨(decoded_list_length_le hB).trans (length_nthF_le 0 x),
    (decoded_list_length_le hQ).trans (length_nthF_le 2 x), ?_, fun b hb => ?_⟩
  · rw [← hs]
    exact (MinimumEquivalentDigraph.size_decodeNat_le _).trans
      (by have := length_iter_le 3 x; simp only [restF]; omega)
  · obtain ⟨q, hq, hql⟩ := payload_of_mem hB hb
    have hql' := hql.trans (length_nthF_le 0 x)
    have hfr := length_frames q
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hq
    rw [← Option.some.inj h₁, ← Option.some.inj h₂]
    exact ⟨(MinimumEquivalentDigraph.size_decodeNat_le _).trans (by omega),
      (MinimumEquivalentDigraph.size_decodeNat_le _).trans (by omega)⟩

private theorem length_encode_rec_le {r : BusRec} {D : ℕ} (h₀ : (recIdx r).size ≤ D)
    (h₁ : (recPhase r).size ≤ D) (h₂ : (recSpot r).size ≤ D) (h₃ : (recSeats r).size ≤ D)
    (h₄ : (recColour r).size ≤ D) (h₅ : (recCap r).size ≤ D) :
    (bitEncode r).length ≤ 11 * D + 5 := by
  obtain ⟨a, b, c, d, e, f⟩ := r
  change (delimit (bitEncode a) ++ (delimit (bitEncode b) ++ (delimit (bitEncode c) ++
    (delimit (bitEncode d) ++ (delimit (bitEncode e) ++ bitEncode f))))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  simp only [recIdx, recPhase, recSpot, recSeats, recColour, recCap] at h₀ h₁ h₂ h₃ h₄ h₅
  omega

private theorem length_encode_st_le {S : RunSt} {D E : ℕ} (h₀ : (stPos S).size ≤ D)
    (h₁ : (stBoarded S).size ≤ D) (hR : (bitEncode (stRecs S)).length ≤ E)
    (h₄ : (stBus S).size ≤ D) (h₅ : (stSpot S).size ≤ D) :
    (bitEncode S).length ≤ 7 * D + 2 * E + 7 := by
  obtain ⟨a, b, R, t, d, e⟩ := S
  change (delimit (bitEncode a) ++ (delimit (bitEncode b) ++ (delimit (bitEncode R) ++
    (delimit (bitEncode t) ++ (delimit (bitEncode d) ++ bitEncode e))))).length ≤ _
  have ht : (bitEncode t).length = 1 := rfl
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode, ht]
  simp only [stPos, stBoarded, stRecs, stBus, stSpot] at h₀ h₁ hR h₄ h₅
  omega

/-- A well-formed solvable instance has a checked certificate of cubic size. -/
private theorem exists_short_cert {x : List Bool} {i : BusOutInstance}
    (hx : bitDecode (α := BusOutInstance) x = some i) (hwf : WellFormed i)
    (hf : BusOutFeasible i) :
    ∃ c : List RunSt, check i c = true ∧ (bitEncode c).length ≤ 1000 * (x.length + 1) ^ 3 := by
  obtain ⟨L, hc, ⟨hL, -⟩, hlen⟩ := exists_run hwf hf
  refine ⟨L, hc, ?_⟩
  obtain ⟨hn, hQ, hs, hBs⟩ := inst_sizes hx
  generalize hX : x.length = X at hn hQ hs hBs ⊢
  obtain ⟨D, hD⟩ : ∃ D, D = 2 * X + 2 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = X * (22 * D + 11) := ⟨_, rfl⟩
  have size_le : ∀ {v m : ℕ}, v ≤ m → v.size ≤ m := fun h =>
    Nat.size_le.2 (h.trans_lt Nat.lt_two_pow_self)
  have hst : ∀ S ∈ L, (bitEncode S).length ≤ 7 * D + 2 * E + 7 := by
    intro S hS
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hS
    obtain ⟨hpos, hR, hB, hp, hu, hj⟩ := hL k hk
    obtain ⟨hRlen, hspec⟩ := recsOk_spec hR
    have hRenc : (bitEncode (stRecs L[k])).length ≤ E := by
      refine (MinimumEquivalentDigraph.length_encode_list_le _ (11 * D + 5) fun r hr => ?_).trans ?_
      · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hr
        obtain ⟨h₀, h₄, h₅⟩ := hspec m hm (by omega)
        obtain ⟨hph, hsp, hse⟩ := hB _ hr
        obtain ⟨hb₁, hb₂⟩ := hBs _ (List.getElem_mem (show m < i.1.length by omega))
        have hcap : (recCap (stRecs L[k])[m]).size ≤ D := by rw [h₅]; omega
        refine length_encode_rec_le (size_le (by omega)) (size_le (by omega))
          ((Nat.size_le_size hsp).trans (by omega)) ((Nat.size_le_size hse).trans hcap) ?_ hcap
        rw [h₄]
        omega
      · rw [hRlen, hE, show 2 * (11 * D + 5) + 1 = 22 * D + 11 by omega]
        exact Nat.mul_le_mul_right _ hn
    exact length_encode_st_le (size_le (by omega)) (size_le (by omega)) hRenc
      (size_le (by omega)) ((Nat.size_le_size hj).trans (by omega))
  have hL' := MinimumEquivalentDigraph.length_encode_list_le L _ hst
  have hLlen : L.length ≤ 2 * X + 1 := by omega
  calc (bitEncode L).length ≤ L.length * (2 * (7 * D + 2 * E + 7) + 1) := hL'
    _ ≤ (2 * X + 1) * (2 * (7 * D + 2 * E + 7) + 1) := Nat.mul_le_mul_right _ hLlen
    _ ≤ 1000 * (X + 1) ^ 3 := by
      subst hE hD
      ring_nf
      nlinarith [sq_nonneg X]

/-- **BUS OUT belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem busOut_mem_NP :
    busOutDec ∈ Cslib.Complexity.NP := by
  classical
  open Polynomial in
    refine ⟨C 1000 * (X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := BusOutInstance) x with
  | none => simp [busOutDec, hx, verify]
  | some i =>
    simp only [busOutDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hwf, hf⟩
      obtain ⟨c, hc, hsize⟩ := exists_short_cert hx hwf hf
      refine ⟨bitEncode c, by simpa using hsize, ?_⟩
      simp [verify, hx, checkR_eq hx (bitDecode_bitEncode c), hc]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List RunSt) w with
      | none => simp [verify, hw] at hv
      | some c =>
        have hc : check i c = true := by simpa [verify, hx, hw, checkR_eq hx hw] using hv
        exact check_sound hc

end MetaMathlibExt.Complexity.NPComplete.BusOut
