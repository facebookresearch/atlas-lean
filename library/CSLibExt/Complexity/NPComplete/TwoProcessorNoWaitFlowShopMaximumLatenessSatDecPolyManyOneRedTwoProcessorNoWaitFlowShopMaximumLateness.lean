/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMaximumLatenessDefs
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Nat

/-!
# SAT reduces to two-processor no-wait flow-shop maximum lateness

Each PARTITION weight gives two jobs. One job can run its second operation while the other
runs its first operation. The latter job has an early deadline. The first machine bounds the
total weight selected before that deadline, and the second machine bounds the remaining weight.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMaximumLateness

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse

private abbrev Row := ℕ × ℕ × ℕ
private abbrev Entry := ℕ × Row

private def jobs (c d e : ℕ) (xs : List ℕ) : List Row :=
  xs.flatMap fun a => [(a, c * a, e), (c * a, 0, d)]

private def transfer (x : Entry) := x.1 + x.2.1
private def finish (x : Entry) := transfer x + x.2.2.1
private def apart (x y : Entry) : Prop :=
  (transfer x ≤ y.1 ∨ transfer y ≤ x.1) ∧
  (finish x ≤ transfer y ∨ finish y ≤ transfer x)

private def onTime (l : List Entry) := ∀ x ∈ l, finish x ≤ x.2.2.2

private theorem timed_iff (rs : List Row) :
    TwoProcessorNoWaitFlowShopMaximumLatenessFeasible (rs, 0, 0) ↔
      ∃ l : List Entry, l.map Prod.snd = rs ∧ l.Pairwise apart ∧ onTime l := by
  constructor
  · rintro ⟨s, t, hs, ht, hw, hd⟩
    let row (j : Fin rs.length) : Entry := (s j, rs.get j)
    refine ⟨List.ofFn row, ?_, ?_, ?_⟩
    · simp [row, List.map_ofFn, Function.comp_def]
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.length_ofFn] at hi hj
      let u : Job (rs, 0, 0) := ⟨i, hi⟩
      let v : Job (rs, 0, 0) := ⟨j, hj⟩
      have huv : u ≠ v := fun he => hij.ne (congrArg Fin.val he)
      have h := ht u v huv
      rw [hw u, hw v] at h
      simpa [row, apart, transfer, finish, u, v, time₁, time₂] using And.intro (hs u v huv) h
    · intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      have h := hd i
      rw [hw i] at h
      simpa [finish, transfer, row, time₁, time₂, dueDate] using h
  · rintro ⟨l, rfl, hp, hd⟩
    let row (j : Job (l.map Prod.snd, 0, 0)) : Entry :=
      l.get ⟨j.val, by simpa using j.isLt⟩
    have sep (j k : Job (l.map Prod.snd, 0, 0)) (hne : j ≠ k) : apart (row j) (row k) := by
      have bound (i : Job (l.map Prod.snd, 0, 0)) : i.val < l.length := by simpa using i.isLt
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      · exact List.pairwise_iff_getElem.mp hp _ _ (bound j) (bound k) h
      · obtain ⟨a, b⟩ := List.pairwise_iff_getElem.mp hp _ _ (bound k) (bound j) h
        exact ⟨a.symm, b.symm⟩
    refine ⟨fun j => (row j).1, fun j => transfer (row j), ?_, ?_, ?_, ?_⟩
    · intro j k h
      simpa [transfer, time₁, row] using (sep j k h).1
    · intro j k h
      simpa [finish, time₂, row] using (sep j k h).2
    · intro j
      simp [transfer, time₁, row]
    · intro j
      simpa [finish, time₂, dueDate, row] using hd (row j) (List.get_mem _ _)

-- An early block contains an ordinary job and its urgent partner, or just the urgent partner.
-- Late blocks contain one ordinary job apiece.
private theorem layOut {ys xs : List ℕ} (h : ys.Sublist xs) (c d e u v : ℕ)
    (hu : u + c * xs.sum + ys.sum ≤ d) (hv : v + (c + 1) * (xs.sum - ys.sum) ≤ e)
    (huv : d ≤ v) :
    ∃ l : List Entry, l.map Prod.snd = jobs c d e xs ∧ l.Pairwise apart ∧ onTime l ∧
      ∀ x ∈ l, (u ≤ x.1 ∧ finish x ≤ d) ∨ (v ≤ x.1 ∧ finish x ≤ e) := by
  induction h generalizing u v with
  | slnil => exact ⟨[], rfl, .nil, by simp [onTime], by simp⟩
  | @cons ys xs a h ih =>
    have hle := h.sum_le_sum (fun _ _ => Nat.zero_le _)
    simp only [List.sum_cons, Nat.mul_add] at hu hv
    have hz : a + xs.sum - ys.sum = a + (xs.sum - ys.sum) := by omega
    rw [hz, Nat.mul_add, Nat.add_mul, one_mul] at hv
    obtain ⟨l, hl, hp, hd, hw⟩ := ih (u + c * a) (v + a + c * a) (by omega) (by omega) (by omega)
    let x : Entry := (v, a, c * a, e)
    let y : Entry := (u, c * a, 0, d)
    refine ⟨x :: y :: l, by simp [jobs, x, y, hl, List.flatMap_cons], ?_, ?_, ?_⟩
    · simp only [List.pairwise_cons, List.forall_mem_cons]
      refine ⟨⟨?_, ?_⟩, ⟨?_, hp⟩⟩
      · dsimp [apart, finish, transfer, x, y]; omega
      · intro z hz'
        rcases hw z hz' with hh | hh <;> dsimp [apart, transfer, finish, x] at * <;> omega
      · intro z hz'
        rcases hw z hz' with hh | hh <;> dsimp [apart, transfer, finish, y] at * <;> omega
    · simpa [onTime, x, y, finish, transfer, List.forall_mem_cons] using
        And.intro (show v + a + c * a ≤ e by omega)
          (And.intro (show u + c * a ≤ d by omega) hd)
    · intro z hz'
      rcases List.mem_cons.mp hz' with rfl | hz'
      · right; dsimp [x, finish, transfer]; omega
      rcases List.mem_cons.mp hz' with rfl | hz'
      · left; dsimp [y, finish, transfer]; omega
      rcases hw z hz' with hh | hh <;> omega
  | @cons_cons ys xs a h ih =>
    simp only [List.sum_cons, Nat.mul_add, Nat.add_sub_add_left] at hu hv
    obtain ⟨l, hl, hp, hd, hw⟩ := ih (u + a + c * a) v (by omega) hv huv
    let x : Entry := (u, a, c * a, e)
    let y : Entry := (u + a, c * a, 0, d)
    refine ⟨x :: y :: l, by simp [jobs, x, y, hl, List.flatMap_cons], ?_, ?_, ?_⟩
    · simp only [List.pairwise_cons, List.forall_mem_cons]
      refine ⟨⟨?_, ?_⟩, ⟨?_, hp⟩⟩
      · dsimp [apart, finish, transfer, x, y]; omega
      · intro z hz'
        rcases hw z hz' with hh | hh <;> dsimp [apart, transfer, finish, x] at * <;> omega
      · intro z hz'
        rcases hw z hz' with hh | hh <;> dsimp [apart, transfer, finish, y] at * <;> omega
    · have hx : u + a + c * a ≤ e := by omega
      have hy : u + a + c * a ≤ d := by omega
      simpa [onTime, x, y, finish, transfer, List.forall_mem_cons] using
        And.intro hx (And.intro hy hd)
    · intro z hz'
      rcases List.mem_cons.mp hz' with rfl | hz'
      · left; dsimp [x, finish, transfer]; omega
      rcases List.mem_cons.mp hz' with rfl | hz'
      · left; dsimp [y, finish, transfer]; omega
      rcases hw z hz' with hh | hh <;> omega

private def load {α : Type} (start len : α → ℕ) (lo hi : ℕ) (x : α) : ℕ :=
  if lo ≤ start x ∧ start x + len x ≤ hi then len x else 0

private theorem capacity {α : Type} (l : List α) (start len : α → ℕ) (lo hi : ℕ)
    (h : l.Pairwise fun x y => start x + len x ≤ start y ∨ start y + len y ≤ start x) :
    (l.map (load start len lo hi)).sum ≤ hi - lo := by
  classical
  let slots (j : Fin l.length) := Finset.Ico (start (l.get j))
    (start (l.get j) + load start len lo hi (l.get j))
  have small (x) : load start len lo hi x ≤ len x := by simp [load]; split <;> omega
  have hd : ((Finset.univ : Finset (Fin l.length)) : Set _).PairwiseDisjoint slots := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro t ht₁ ht₂
    obtain ⟨a, b⟩ := Finset.mem_Ico.mp ht₁
    obtain ⟨f, g⟩ := Finset.mem_Ico.mp ht₂
    have h' : start (l.get i) + len (l.get i) ≤ start (l.get j) ∨
        start (l.get j) + len (l.get j) ≤ start (l.get i) := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
      · exact List.pairwise_iff_getElem.mp h _ _ i.isLt j.isLt hlt
      · exact (List.pairwise_iff_getElem.mp h _ _ j.isLt i.isLt hlt).symm
    have := small (l.get i)
    have := small (l.get j)
    omega
  have hs : Finset.univ.biUnion slots ⊆ Finset.Ico lo hi := by
    intro t ht
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨a, b⟩ := Finset.mem_Ico.mp hj
    simp only [List.get_eq_getElem] at a
    dsimp [load] at b
    split at b <;> apply Finset.mem_Ico.mpr <;> omega
  have hb := Finset.card_le_card hs
  rw [Finset.card_biUnion hd] at hb
  simpa [slots, ← List.sum_ofFn, ← List.map_ofFn, Function.comp_def] using hb

private abbrev firstLoad (d : ℕ) := load (α := Entry) Prod.fst (fun x => x.2.1) 0 d
private abbrev secondLoad (d e : ℕ) :=
  load (α := Entry) transfer (fun x => x.2.2.1) d e

private theorem readSplit (xs : List ℕ) (c d e : ℕ) (l : List Entry)
    (hr : l.map Prod.snd = jobs c d e xs) (ht : onTime l) :
    ∃ ys : List ℕ, ys.Sublist xs ∧ c * xs.sum + ys.sum ≤ (l.map (firstLoad d)).sum ∧
      c * (xs.sum - ys.sum) ≤ (l.map (secondLoad d e)).sum := by
  induction xs generalizing l with
  | nil => exact ⟨[], .slnil, by simp, by simp⟩
  | cons a xs ih =>
    cases l with
    | nil => simp [jobs] at hr
    | cons x l =>
      cases l with
      | nil => simp [jobs] at hr
      | cons y l =>
        change x.2 :: y.2 :: l.map Prod.snd = _ :: _ :: jobs c d e xs at hr
        obtain ⟨hx, hy, hr⟩ := by simpa only [List.cons.injEq] using hr
        obtain ⟨s, hs, h₁, h₂⟩ := ih l hr (fun z hz => ht z (by simp [hz]))
        have ha := ht x (by simp)
        have hb := ht y (by simp)
        simp only [finish, transfer, hx, hy, Nat.add_zero] at ha hb
        have hu : firstLoad d y = c * a := by simp [firstLoad, load, hy, hb]
        simp only [List.map_cons, List.sum_cons, hu]
        by_cases he : x.1 + a ≤ d
        · refine ⟨a :: s, hs.cons_cons a, ?_, ?_⟩
          · simp [List.sum_cons, Nat.mul_add, firstLoad, load, hx, he] at *
            omega
          · simp only [List.sum_cons, Nat.add_sub_add_left]
            omega
        · have hl : secondLoad d e x = c * a := by
            simp [secondLoad, load, transfer, hx, ha, show d ≤ x.1 + a by omega]
          refine ⟨s, hs.cons a, ?_, ?_⟩
          · simp only [Nat.mul_add]; omega
          · have := hs.sum_le_sum (fun _ _ => Nat.zero_le _)
            rw [show a + xs.sum - s.sum = a + (xs.sum - s.sum) by omega, Nat.mul_add, hl]
            omega

private def early (b : ℕ) := (b + 1) * (2 * b) + b
private def late (b : ℕ) := early b + ((b + 1) + 1) * b

private theorem gadget (xs : List ℕ) (b : ℕ) (ht : xs.sum = 2 * b) :
    TwoProcessorNoWaitFlowShopMaximumLatenessFeasible
      (jobs (b + 1) (early b) (late b) xs, 0, 0) ↔ ∃ ys : List ℕ, ys.Sublist xs ∧ ys.sum = b := by
  rw [timed_iff]
  constructor
  · rintro ⟨l, hl, hp, hd⟩
    obtain ⟨ys, hys, h₁, h₂⟩ := readSplit _ _ _ _ _ hl hd
    have hf := capacity l Prod.fst (fun x => x.2.1) 0 (early b) (hp.imp fun h => h.1)
    have hs := capacity l transfer (fun x => x.2.2.1) (early b) (late b) (hp.imp fun h => h.2)
    have a := h₁.trans hf
    have z := h₂.trans hs
    rw [ht] at a z
    simp only [early, late, Nat.sub_zero, Nat.add_sub_cancel_left, Nat.add_mul, one_mul] at a z
    refine ⟨ys, hys, ?_⟩
    by_contra hn
    have hbig : b + 1 ≤ 2 * b - ys.sum := by omega
    have := Nat.mul_le_mul_left (b + 1) hbig
    nlinarith only [this, z]
  · rintro ⟨ys, hy, he⟩
    obtain ⟨l, hl, hp, hd, _⟩ := layOut hy (b + 1) (early b) (late b) 0 (early b)
      (by simp [early, ht, he]) (by simp [late, ht, he, Nat.two_mul]) le_rfl
    exact ⟨l, hl, hp, hd⟩

/-! ### Encoding the scheduling instance on binary encodings -/

private def pack (x y : Bits) := delimit x ++ y

-- The current word starts with the target sum and then lists the unread doubled weights.
private def emit (r : Bits) : Bits :=
  let b := decodeNat (firstFrame r)
  let a := decodeNat (firstFrame (afterFrame r))
  bitEncode ([(a, (b + 1) * a, late b), ((b + 1) * a, 0, early b)] : List Row)

private abbrev Computes (f : Bits → ℕ) := IsPolyTime fun x => encodeNat (f x)

private theorem plus {f g : Bits → ℕ} (hf : Computes f) (hg : Computes g) :
    Computes fun x => f x + g x := by
  simpa only [decode_encodeNat] using polyEncodeAdd hf hg

private theorem times {f g : Bits → ℕ} (hf : Computes f) (hg : Computes g) :
    Computes fun x => f x * g x := by
  simpa only [decode_encodeNat] using polyEncodeMul hf hg

private theorem polyEmit : IsPolyTime emit := by
  have number {f : Bits → Bits} (hf : IsPolyTime f) : Computes fun x => decodeNat (f x) := by
    simpa only [decode_encodeNat, Nat.add_zero] using
      polyEncodeAdd hf (polyConst (encodeNat 0))
  have hb := number polyFirstFrame
  have ha := number (polyAfterFrame.comp polyFirstFrame)
  have one : Computes (fun _ => 1) := polyConst _
  have hc := plus hb one
  have hd := plus (times hc (times (show Computes (fun _ => 2) from polyConst _) hb)) hb
  have he := plus hd (times (plus hc one) hb)
  have hw := times hc ha
  exact polyPack (polyPack ha (polyPack hw he))
    (polyPack (polyPack hw (polyPack (polyConst (encodeNat 0)) hd)) (polyConst []))

-- Padding pays for the two records emitted per iteration. Shortening the unread input by
-- one bit releases at least one whole record pair's length bound.
private noncomputable def state (p : Polynomial ℕ) (r acc : Bits) :=
  pack r (pack (List.replicate ((Polynomial.X * p).eval r.length) false) acc)

private noncomputable def advance (p : Polynomial ℕ) (s : Bits) :=
  let r := firstFrame s
  state p (pack (firstFrame r) (afterFrame (afterFrame r)))
    (afterFrame (afterFrame s) ++ emit r)

private noncomputable def step (p : Polynomial ℕ) (s : Bits) :=
  if (afterFrame (firstFrame s)).isEmpty then s
  else if decide ((advance p s).length ≤ s.length) then advance p s else s

private theorem makeState (p : Polynomial ℕ) {r a : Bits → Bits} (hr : IsPolyTime r)
    (ha : IsPolyTime a) : IsPolyTime fun s => state p (r s) (a s) :=
  polyPack hr (polyPack (hr.comp (polySize _)) ha)

private theorem iterates (p : Polynomial ℕ) :
    IsPolyTime fun s : Bits => (step p)^[(bitEncode s).length + 1] s := by
  have hid : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hrest := polyFirstFrame.comp polyAfterFrame
  have hn : IsPolyTime (advance p) :=
    makeState p (polyPack (polyFirstFrame.comp polyFirstFrame) (hrest.comp polyAfterFrame))
      (polyAppend (polyAfterFrame.comp polyAfterFrame) (polyFirstFrame.comp polyEmit))
  have hg := (polyPair hid hn).comp polyLengthLe
  have hstep : IsPolyTime (step p) :=
    polyIte (hrest.comp polyIsEmpty) hid (polyIte hg hn hid)
  apply hstep.iterate 0
  intro s
  simp only [step, length_bitEncode_bits]
  by_cases h : (advance p s).length ≤ s.length
  · split_ifs <;> omega
  · simp [h]

private theorem fitsStep (p : Polynomial ℕ) (hp : ∀ r, (emit r).length ≤ p.eval r.length)
    (r t acc : Bits) (hlt : t.length < r.length) :
    (state p t (acc ++ emit r)).length ≤ (state p r acc).length := by
  have hm := TM2Composition.eval_mono p hlt.le
  have key := (Nat.add_le_add (Nat.mul_le_mul_left t.length hm) (hp r)).trans
    (show t.length * p.eval r.length + p.eval r.length ≤ r.length * p.eval r.length by
      simpa [Nat.add_mul] using Nat.mul_le_mul_right (p.eval r.length) hlt)
  simp only [state, pack, List.length_append, length_delimit, List.length_replicate,
    Polynomial.eval_mul, Polynomial.eval_X]
  omega

private theorem run (p : Polynomial ℕ) (hp : ∀ r, (emit r).length ≤ p.eval r.length)
    (b : ℕ) (xs : List ℕ) (acc : Bits) (k : ℕ) (hk : xs.length ≤ k) :
    afterFrame (afterFrame ((step p)^[k]
      (state p (pack (encodeNat b) (bitEncode xs)) acc))) =
        acc ++ bitEncode (jobs (b + 1) (early b) (late b) xs) := by
  induction xs generalizing acc k with
  | nil =>
    have hfix : step p (state p (pack (encodeNat b) []) acc) =
        state p (pack (encodeNat b) []) acc := by
      simp only [step, state, pack, firstFrame_delimit, afterFrame_delimit, List.isEmpty_nil,
        ite_true]
    change afterFrame (afterFrame ((step p)^[k] (state p (pack (encodeNat b) []) acc))) =
      acc ++ []
    rw [Function.iterate_fixed hfix]
    simp [state, pack]
  | cons a xs ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      let r := pack (encodeNat b) (pack (encodeNat a) (bitEncode xs))
      let t := pack (encodeNat b) (bitEncode xs)
      have hlt : t.length < r.length := by simp [r, t, pack, length_delimit]
      have hstep : step p (state p r acc) = state p t (acc ++ emit r) := by
        have hne : (pack (encodeNat a) (bitEncode xs)).isEmpty = false := by
          cases h : encodeNat a <;> rfl
        have hnext : advance p (state p r acc) = state p t (acc ++ emit r) := by
          simp [advance, state, r, t, pack]
        have hbusy : (afterFrame (firstFrame (state p r acc))).isEmpty = false := by
          simpa [state, r, pack] using hne
        simp [step, hbusy, hnext, fitsStep p hp r t acc hlt]
      change afterFrame (afterFrame ((step p)^[k + 1] (state p r acc))) = _
      rw [Function.iterate_succ_apply, hstep, ih _ k (by simpa using hk)]
      have he : emit r =
          bitEncode ([(a, (b + 1) * a, late b), ((b + 1) * a, 0, early b)] : List Row) := by
        simp [emit, r, pack]
      rw [he, List.append_assoc]
      simp [jobs, Cslib.Complexity.DenseSAT.Converter.bitEncode_cons, List.append_assoc,
        show bitEncode ([] : List Row) = [] from rfl]

private theorem encodeJobs : ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ xs b,
    f (Cslib.Complexity.Karp.encodeSS xs b) =
      bitEncode ((jobs (b + 1) (early b) (late b) xs, 0, 0) :
        TwoProcessorNoWaitFlowShopMaximumLatenessInstance) := by
  obtain ⟨p, hp⟩ := polyEmit.length_bound
  have hid : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hj := (((makeState p hid (polyConst [])).comp (iterates p)).comp polyAfterFrame).comp
    polyAfterFrame
  refine ⟨_, polyPack hj (polyConst (bitEncode ((0 : ℕ), (0 : ℕ)))), ?_⟩
  intro xs b
  have he : Cslib.Complexity.Karp.encodeSS xs b = pack (encodeNat b) (bitEncode xs) := by
    rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap]
    rfl
  rw [he]
  dsimp only [Function.comp_apply]
  rw [run p hp b xs [] _ (by
    have hlength : xs.length ≤ (bitEncode xs).length := by
      rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap]
      exact Cslib.Complexity.Karp.SSVerify.length_le_flatMap xs
    rw [length_bitEncode_bits]
    simp only [state, pack, List.length_append, length_delimit]
    omega)]
  rfl

/-- **SAT reduces to TWO-PROCESSOR NO-WAIT FLOW-SHOP MAXIMUM LATENESS.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Röck (1984); Brucker and Knust's classification
(`F2|no-wait|Lmax`). -/
public theorem satDec_polyManyOneRed_twoProcessorNoWaitFlowShopMaximumLateness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoProcessorNoWaitFlowShopMaximumLatenessDec
    := by
  obtain ⟨f, hf, henc⟩ := encodeJobs
  let part := Partition.reduceToSubsetSum
  let red (x : Bits) := if (bitDecode (α := List ℕ) x).isSome then f (part x) else []
  have hs := Partition.partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  have hid : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine hs.trans ⟨red, polyIte (polyDecodable_list polyDecodable_nat _ hid)
      (Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp hf) (polyConst []), ?_⟩
  intro x
  classical
  cases h : bitDecode (α := List ℕ) x with
  | none => simp [red, h, Partition.partitionDec]; rfl
  | some as =>
    have ht : (as.map (· * 2)).sum = 2 * as.sum := by
      simpa [Nat.mul_comm] using List.sum_map_mul_right as id 2
    rw [Bool.eq_iff_iff]
    simp only [red, part, h, Option.isSome_some, ↓reduceIte, Partition.reduceToSubsetSum,
      henc, Partition.partitionDec, twoProcessorNoWaitFlowShopMaximumLatenessDec,
      bitDecode_bitEncode, decide_eq_true_eq, WellFormed, true_and]
    rw [gadget _ _ ht, Partition.feasible_iff_doubled_sublist]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMaximumLateness
