/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesMeanFlowTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-!
# Two-machine MPM flow shop with total completion time in NP

The certificate gives a table of start times, machine assignments and finish times, and a
prefix sum of the last-stage finish times. It also supplies indices for scanning the table.
Closure under successor up to each list length guarantees coverage; the verifier never loops
up to an unchecked binary value. Each addition is checked by a two-item subset-sum test.
A missing table entry has a fixed default and is subject to the same checks as an explicit
entry. Thus an accepted table always describes a total schedule, even if it is ragged.

`Reads` and `Tests` track polynomial-time implementations on raw bit strings. In particular,
`Tests.all` extends the current input with one decoded list element at a time. This lets us
verify the schedule directly in terms of lists, without assuming canonical encodings. The
outer verifier checks decodability separately, before using the specification of `testsCheck`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesMeanFlowTime

open BitstringEncoding Computability ComplexityTheory
open MPMFlowShopThreeMachines (MPMFlowShopInstance IsMPMFlowShopSchedule machineSet)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity FramedCNF Karp
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode polyDecode polyConst polyFromRaw)
open IsPolyTime (combine)

/-! ### Reading fields and checking predicates on arbitrary successful decodings -/

section

variable {X A B : Type} [BitstringEncoding X] [BitstringEncoding A] [BitstringEncoding B]

@[expose] public def Reads (f : X → A) : Prop :=
  ∃ r : List Bool → List Bool, IsPolyTime r ∧
    ∀ s x, bitDecode s = some x → bitDecode (r s) = some (f x)

@[expose] public def Tests (P : X → Prop) : Prop :=
  ∃ r : List Bool → Bool, IsPolyTime r ∧ ∀ s x, bitDecode s = some x → (r s = true ↔ P x)

public theorem Reads.input : Reads (fun x : X => x) :=
  ⟨id, polyDecode polyEncode, fun _ _ h => h⟩

public theorem Reads.const (a : A) : Reads (fun _ : X => a) :=
  ⟨_, polyConst (bitEncode a), fun _ _ _ => bitDecode_bitEncode _⟩

public theorem Reads.fst {f : X → A × B} (h : Reads f) : Reads (fun x => (f x).1) := by
  obtain ⟨_, hp, hd⟩ := h
  exact ⟨_, hp.comp polyFirstFrame, fun s x h => (decode_pair_fields (hd s x h)).1⟩

public theorem Reads.snd {f : X → A × B} (h : Reads f) : Reads (fun x => (f x).2) := by
  obtain ⟨_, hp, hd⟩ := h
  exact ⟨_, hp.comp polyAfterFrame, fun s x h => (decode_pair_fields (hd s x h)).2⟩

public theorem Reads.lift {f : X → A} (h : Reads f) : Reads (fun y : X × B => f y.1) := by
  obtain ⟨_, hp, hd⟩ := h
  exact ⟨_, polyFirstFrame.comp hp, fun _ _ hx => hd _ _ (decode_pair_fields hx).1⟩

public theorem unpackNat {f : X → ℕ} (h : Reads f) :
    ∃ r : List Bool → List Bool, IsPolyTime r ∧
      ∀ s x, bitDecode s = some x → decodeNat (r s) = f x := by
  obtain ⟨r, hp, hd⟩ := h
  exact ⟨r, hp, fun s x h => Option.some.inj (hd s x h)⟩

variable {a b c : X → ℕ} {xs : X → List A} {P Q : X → Prop}

private theorem Reads.get {d : A} (hl : Reads xs) (ha : Reads a) :
    Reads (fun x => (xs x).getD (a x) d) := by
  obtain ⟨l, pl, dl⟩ := hl
  obtain ⟨i, pi, di⟩ := unpackNat ha
  refine ⟨_, polyIte (polyFrameLt pi pl) (polyFrameAt pi pl) (polyConst (bitEncode d)), ?_⟩
  intro s x h
  have hd := dl s x h
  dsimp only
  rw [frameLt_decode hd, ← di s x h]
  by_cases hi : decodeNat (i s) < (xs x).length
  · rw [ite_eq_left (decide_eq_true hi), List.getD_eq_getElem _ _ hi]
    exact frameAt_decode hd hi
  · simp [hi]

private theorem Reads.index (ha : Reads a) (hl : Reads xs) :
    Tests (fun x => a x < (xs x).length) := by
  obtain ⟨_, pl, dl⟩ := hl
  obtain ⟨_, pi, di⟩ := unpackNat ha
  refine ⟨_, polyFrameLt pi pl, fun s x h => ?_⟩
  rw [frameLt_decode (dl s x h), di s x h, decide_eq_true_eq]

private theorem Reads.count (hl : Reads xs) (ha : Reads a) :
    Tests (fun x => (xs x).length = a x) := by
  obtain ⟨_, pl, dl⟩ := hl
  obtain ⟨_, pi, di⟩ := unpackNat ha
  refine ⟨_, polyFrameCountEq pi pl, fun s x h => ?_⟩
  rw [frameCountEq_decode (dl s x h), di s x h, decide_eq_true_eq]

public theorem Reads.eq (ha : Reads a) (hb : Reads b) : Tests (fun x => a x = b x) := by
  obtain ⟨_, pa, da⟩ := unpackNat ha
  obtain ⟨_, pb, db⟩ := unpackNat hb
  refine ⟨_, polyNatEq pa pb, fun s x h => ?_⟩
  rw [da s x h, db s x h, decide_eq_true_eq]

public theorem Reads.lt (ha : Reads a) (hb : Reads b) : Tests (fun x => a x < b x) := by
  obtain ⟨_, pa, da⟩ := unpackNat ha
  obtain ⟨_, pb, db⟩ := unpackNat hb
  refine ⟨_, polyNatLt pa pb, fun s x h => ?_⟩
  rw [da s x h, db s x h, decide_eq_true_eq]

-- Select both summands, normalising even noncanonical payloads before the subset-sum check.
private theorem Reads.add (ha : Reads a) (hb : Reads b) (hc : Reads c) :
    Tests (fun x => a x + b x = c x) := by
  obtain ⟨u, pu, du⟩ := unpackNat ha
  obtain ⟨v, pv, dv⟩ := unpackNat hb
  obtain ⟨w, pw, dw⟩ := unpackNat hc
  have hn := NormalizeMachine.isPolyTime_normalizeNat
  have pe := polyPack (pw.comp hn) (polyPack (pu.comp hn) ((pv.comp hn).comp polyDelimit))
  refine ⟨_, (polyPair pe (polyConst [true, true])).comp isPolyTime_ssCheck, fun s x h => ?_⟩
  simp only [Function.comp_apply, normalizeNat_eq_encode_decode, du s x h, dv s x h, dw s x h]
  simpa [encodeSS, SSVerify.pick] using SSVerify.ssCheck_encode [a x, b x] (c x) [true, true]

private theorem Tests.congr (h : Tests P) (e : ∀ x, P x ↔ Q x) : Tests Q :=
  (show P = Q from funext fun x => propext (e x)) ▸ h

public theorem Tests.and (hp : Tests P) (hq : Tests Q) : Tests (fun x => P x ∧ Q x) := by
  obtain ⟨_, p, u⟩ := hp
  obtain ⟨_, q, v⟩ := hq
  exact ⟨_, combine Bool.and p q, fun s x h => by rw [Bool.and_eq_true, u s x h, v s x h]⟩

private theorem Tests.not (hp : Tests P) : Tests (fun x => ¬P x) := by
  obtain ⟨_, p, u⟩ := hp
  exact ⟨_, polyNotB p, fun s x h => by simp only [← u s x h]; simp⟩

public theorem Tests.imp (hp : Tests P) (hq : Tests Q) : Tests (fun x => P x → Q x) :=
  (hp.and hq.not).not.congr fun _ => by simp

private theorem Tests.or (hp : Tests P) (hq : Tests Q) : Tests (fun x => P x ∨ Q x) :=
  (hp.not.imp hq).congr fun _ => by tauto

public theorem Reads.le (ha : Reads a) (hb : Reads b) : Tests (fun x => a x ≤ b x) :=
  (hb.lt ha).not.congr fun _ => not_lt

public theorem decodePack {s t : List Bool} {x : X} {a : A}
    (hx : bitDecode s = some x) (ha : bitDecode t = some a) :
    bitDecode (delimit s ++ t) = some (x, a) := by
  change (match undelimit (delimit s ++ t) with
    | none => none
    | some (p, q) => match bitDecode (α := X) p, bitDecode (α := A) q with
      | some i, some j => some (i, j)
      | _, _ => none) = _
  rw [undelimit_delimit]
  simp [hx, ha]

public theorem Tests.all {R : X → A → Prop} (hl : Reads xs)
    (hr : Tests fun y : X × A => R y.1 y.2) : Tests (fun x => ∀ a ∈ xs x, R x a) := by
  classical
  obtain ⟨l, pl, dl⟩ := hl
  obtain ⟨r, pr, dr⟩ := hr
  refine ⟨_, polyAllF (P := fun s t => r (delimit s ++ t))
    ((polyPack polyFirstFrame polyAfterFrame).comp pr)
    (polyDecode polyEncode (f := fun s : List Bool => s)) pl, fun s x h => ?_⟩
  rw [allF_decode (Q := fun a => decide (R x a)) (dl s x h) (fun t a ht =>
    Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact dr _ _ (decodePack h ht)))]
  simp

public theorem Tests.ex {R : X → A → Prop} (hl : Reads xs)
    (hr : Tests fun y : X × A => R y.1 y.2) : Tests (fun x => ∃ a ∈ xs x, R x a) :=
  (Tests.all (R := fun x a => ¬R x a) hl hr.not).not.congr fun _ => by simp

private theorem Reads.mem {l : X → List ℕ} (ha : Reads a) (hl : Reads l) :
    Tests (fun x => a x ∈ l x) := by
  obtain ⟨r, pr, dr⟩ := unpackNat ha
  obtain ⟨_, pl, dl⟩ := hl
  refine ⟨_, polyAnyF (P := fun s t => decide (decodeNat s = decodeNat t))
    (polyNatEq polyFirstFrame polyAfterFrame) pr pl, fun s x h => ?_⟩
  rw [anyF_decode (Q := fun n => decide (a x = n)) (dl s x h) (fun t n ht => by
    have e : decodeNat t = n := Option.some.inj ht
    rw [dr s x h, e])]
  simp

end

/-! ### The certificate and the local checks -/

private abbrev Inst := MPMFlowShopInstance
private abbrev Cell := ℕ × ℕ × ℕ
private abbrev Table := List (List Cell)
private abbrev Cert := List ℕ × Table × List ℕ

private def cell (t : Table) (p j : ℕ) : Cell := (t.getD p []).getD j (0, 0, 0)

private def covers (r : List ℕ) (l : List (List ℕ)) : Prop :=
  0 ∈ r ∧ ∀ j ∈ r, j < l.length → ∃ k ∈ r, j + 1 = k

private theorem covers.mem {r : List ℕ} {l : List (List ℕ)} (h : covers r l) {j : ℕ}
    (hj : j ≤ l.length) : j ∈ r := by
  induction j with
  | zero => exact h.1
  | succ j ih =>
    obtain ⟨_, hk, rfl⟩ := h.2 j (ih (by omega)) hj
    exact hk

private def distinctSets (r : List ℕ) (l : List (List ℕ)) : Prop :=
  ∀ p ∈ r, p < l.length → ∀ q ∈ r, q < l.length →
    (l.getD p []).toFinset = (l.getD q []).toFinset → p = q

private theorem distinct_iff {r : List ℕ} {l : List (List ℕ)} (h : covers r l) :
    distinctSets r l ↔ (l.map List.toFinset).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro hd p q he
    have hp : p.val < l.length := by simpa using p.isLt
    have hq : q.val < l.length := by simpa using q.isLt
    apply Fin.ext
    apply hd _ (h.mem hp.le) hp _ (h.mem hq.le) hq
    rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hq]
    simpa only [List.getElem_map] using he
  · intro hd p _ hp q _ hq he
    rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hq] at he
    exact congrArg Fin.val (@hd ⟨p, by simpa⟩ ⟨q, by simpa⟩ (by
      simpa only [List.getElem_map] using he))

private def valid (i : Inst) (r : List ℕ) : Prop :=
  FlowShopScheduling.WellFormed i.1 ∧ i.2.length = i.1.1 ∧
    (∀ μ ∈ i.2, μ ≠ [] ∧ ∀ m ∈ μ, m < 2) ∧ distinctSets r i.2

private theorem valid_iff {i : Inst} {r : List ℕ} (h : covers r i.2) :
    valid i r ↔ WellFormed i := by
  unfold valid
  rw [distinct_iff h]
  rfl

-- The first two fields of each cell are start and finish; the last is the machine.
private def compatible (p j q k : ℕ) (u v : Cell) : Prop :=
  (p = q ∧ j = k) ∨ u.2.2 ≠ v.2.2 ∨
    (u.1 ≠ v.1 ∧ (u.2.1 ≤ v.1 ∨ v.2.1 ≤ u.1))

private def localCheck (i : Inst) (c : Cert) (p j : ℕ) : Prop :=
  let u := cell c.2.1 p j
  u.2.2 ∈ i.2.getD p [] ∧
  u.1 + (i.1.2.1.getD j []).getD p 0 = u.2.1 ∧
  (∀ q ∈ c.1, q < i.1.1 → p + 1 = q → u.2.1 ≤ (cell c.2.1 q j).1) ∧
  (p + 1 = i.1.1 → ∀ k ∈ c.1, j + 1 = k → c.2.2.getD j 0 + u.2.1 = c.2.2.getD k 0) ∧
  ∀ q ∈ c.1, q < i.1.1 → ∀ k ∈ c.1, k < i.1.2.1.length →
    compatible p j q k u (cell c.2.1 q k)

private def check (i : Inst) (c : Cert) : Prop :=
  covers c.1 i.2 ∧ covers c.1 i.1.2.1 ∧ valid i c.1 ∧ c.2.2.getD 0 0 = 0 ∧
  (∀ n ∈ c.1, i.1.2.1.length = n → c.2.2.getD n 0 ≤ i.1.2.2) ∧
  ∀ p ∈ c.1, p < i.1.1 → ∀ j ∈ c.1, j < i.1.2.1.length → localCheck i c p j

/-! ### Polynomial time for the local checks -/

section

variable {X : Type} [BitstringEncoding X]

private theorem Reads.cell {t : X → Table} {p j : X → ℕ} (ht : Reads t) (hp : Reads p)
    (hj : Reads j) : Reads (fun x => cell (t x) (p x) (j x)) := (ht.get hp).get hj

private theorem testsCovers {r : X → List ℕ} {l : X → List (List ℕ)} (hr : Reads r)
    (hl : Reads l) : Tests (fun x => covers (r x) (l x)) := by
  unfold covers
  refine Tests.and ((Reads.const 0).mem hr) (Tests.all hr ?_)
  refine Tests.imp (Reads.input.snd.index hl.lift) (Tests.ex hr.lift ?_)
  exact Reads.input.fst.snd.add (Reads.const 1) Reads.input.snd

private theorem testsSet {a b : X → List ℕ} (ha : Reads a) (hb : Reads b) :
    Tests (fun x => (a x).toFinset = (b x).toFinset) := by
  have sub {u v : X → List ℕ} (hu : Reads u) (hv : Reads v) :
      Tests (fun x => ∀ m ∈ u x, m ∈ v x) := by
    exact Tests.all hu (Reads.input.snd.mem hv.lift)
  refine ((sub ha hb).and (sub hb ha)).congr fun x => ?_
  simp only [Finset.ext_iff, List.mem_toFinset]
  exact ⟨fun h m => ⟨h.1 m, h.2 m⟩, fun h => ⟨fun m => (h m).1, fun m => (h m).2⟩⟩

private theorem testsCompatible {p j q k : X → ℕ} {u v : X → Cell}
    (hp : Reads p) (hj : Reads j) (hq : Reads q) (hk : Reads k) (hu : Reads u) (hv : Reads v) :
    Tests (fun x => compatible (p x) (j x) (q x) (k x) (u x) (v x)) :=
  ((hp.eq hq).and (hj.eq hk)).or (((hu.snd.snd.eq hv.snd.snd).not).or
    ((hu.fst.eq hv.fst).not.and ((hu.snd.fst.le hv.fst).or (hv.snd.fst.le hu.fst))))

private theorem testsValid {i : X → Inst} {r : X → List ℕ} (hi : Reads i) (hr : Reads r) :
    Tests (fun x => valid (i x) (r x)) := by
  have hs := hi.fst.fst
  have hm := hi.snd
  unfold valid FlowShopScheduling.WellFormed distinctSets
  refine Tests.and (Tests.and ((Reads.const 0).lt hs) (Tests.and ?_
    ((Reads.const 0).lt hi.fst.snd.snd))) (Tests.and (hm.count hs) (Tests.and ?_ ?_))
  · exact Tests.all hi.fst.snd.fst (Reads.input.snd.count hs.lift)
  · refine Tests.all hm (Tests.and ?_ (Tests.all Reads.input.snd (Reads.input.snd.lt
      (Reads.const 2))))
    exact ((Reads.const 0).index Reads.input.snd).congr fun _ => List.length_pos_iff
  · refine Tests.all hr (Tests.imp (Reads.input.snd.index hm.lift) (Tests.all hr.lift
      (Tests.imp (Reads.input.snd.index hm.lift.lift) (Tests.imp ?_ ?_))))
    · exact testsSet (hm.lift.lift.get Reads.input.fst.snd) (hm.lift.lift.get Reads.input.snd)
    · exact Reads.input.fst.snd.eq Reads.input.snd

private theorem testsLocal {i : X → Inst} {c : X → Cert} {p j : X → ℕ}
    (hi : Reads i) (hc : Reads c) (hp : Reads p) (hj : Reads j) :
    Tests (fun x => localCheck (i x) (c x) (p x) (j x)) := by
  have hr := hc.fst
  have ht := hc.snd.fst
  have hs := hc.snd.snd
  have hu := ht.cell hp hj
  have hn := hi.fst.fst
  have hl := hi.fst.snd.fst
  unfold localCheck
  refine Tests.and (hu.snd.snd.mem (hi.snd.get hp)) (Tests.and
    (hu.fst.add ((hl.get hj).get hp) hu.snd.fst) (Tests.and ?_ (Tests.and ?_ ?_)))
  · refine Tests.all hr (Tests.imp (Reads.input.snd.lt hn.lift)
      (Tests.imp (hp.lift.add (Reads.const 1) Reads.input.snd) ?_))
    exact hu.snd.fst.lift.le (ht.lift.cell Reads.input.snd hj.lift).fst
  · refine Tests.imp (hp.add (Reads.const 1) hn) (Tests.all hr (Tests.imp
      (hj.lift.add (Reads.const 1) Reads.input.snd) ?_))
    exact (hs.lift.get hj.lift).add hu.snd.fst.lift (hs.lift.get Reads.input.snd)
  · refine Tests.all hr (Tests.imp (Reads.input.snd.lt hn.lift)
      (Tests.all hr.lift (Tests.imp (Reads.input.snd.index hl.lift.lift) ?_)))
    exact testsCompatible hp.lift.lift hj.lift.lift Reads.input.fst.snd Reads.input.snd
      hu.lift.lift (ht.lift.lift.cell Reads.input.fst.snd Reads.input.snd)

private theorem testsCheck : Tests (fun x : Inst × Cert => check x.1 x.2) := by
  have hi := (Reads.input (X := Inst × Cert)).fst
  have hc := (Reads.input (X := Inst × Cert)).snd
  have hr := hc.fst
  have hl := hi.fst.snd.fst
  unfold check
  refine Tests.and (testsCovers hr hi.snd) (Tests.and (testsCovers hr hl) (Tests.and
    (testsValid hi hr) (Tests.and ((hc.snd.snd.get (Reads.const 0)).eq (Reads.const 0))
    (Tests.and ?_ ?_))))
  · exact Tests.all hr (Tests.imp (hl.lift.count Reads.input.snd)
      ((hc.snd.snd.lift.get Reads.input.snd).le hi.fst.snd.snd.lift))
  · refine Tests.all hr (Tests.imp (Reads.input.snd.lt hi.fst.fst.lift)
      (Tests.all hr.lift (Tests.imp (Reads.input.snd.index hl.lift.lift) ?_)))
    exact testsLocal hi.lift.lift hc.lift.lift Reads.input.fst.snd Reads.input.snd

end

private theorem verifier : ∃ v : List Bool × List Bool → Bool, IsPolyTime v ∧
    ∀ x w, v (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ check i c := by
  obtain ⟨r, pr, dr⟩ := testsCheck
  have pn := polyDecodable_nat
  have pl := polyDecodable_list pn
  have pm := polyDecodable_list pl
  have pi : PolyDecodable Inst := polyDecodable_prod
    (polyDecodable_prod pn (polyDecodable_prod pm pn)) pm
  have pt := polyDecodable_list (polyDecodable_list
    (polyDecodable_prod pn (polyDecodable_prod pn pn)))
  have pc : PolyDecodable Cert := polyDecodable_prod pl (polyDecodable_prod pt pl)
  refine ⟨fun q => (bitDecode (α := Inst) q.1).isSome && (bitDecode (α := Cert) q.2).isSome &&
    r (delimit q.1 ++ q.2), ?_, ?_⟩
  · have pu : IsPolyTime unframeBits := polyBlocks _ _ _
    have px := polyFirstFrame.comp pu
    have pw := polyAfterFrame.comp pu
    apply polyFromRaw (combine Bool.and (combine Bool.and (pi _ px) (pc _ pw))
      ((polyPack px pw).comp pr))
    rintro ⟨x, w⟩
    have e : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [e, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  · intro x w
    simp only [Bool.and_eq_true, Option.isSome_iff_exists]
    constructor
    · rintro ⟨⟨⟨i, hi⟩, ⟨c, hc⟩⟩, h⟩
      exact ⟨i, c, hi, hc, (dr _ _ (decodePack hi hc)).mp h⟩
    · rintro ⟨i, c, hi, hc, h⟩
      exact ⟨⟨⟨i, hi⟩, ⟨c, hc⟩⟩, (dr _ _ (decodePack hi hc)).mpr h⟩

/-! ### Soundness -/

private abbrev Stage (i : Inst) := Fin i.1.1
private abbrev Job (i : Inst) := Fin i.1.2.1.length
private abbrev Schedule (i : Inst) := Stage i → Job i → ℕ

private def cost (t : Table) (p n : ℕ) := ∑ j ∈ Finset.range n, (cell t p j).2.1

private theorem sound {i : Inst} {c : Cert} (h : check i c) :
    WellFormed i ∧ MPMFlowShopTwoMachinesMeanFlowTimeFeasible i := by
  obtain ⟨hr, hj, hv, hz, hb, ho⟩ := h
  have hw := (valid_iff hr).mp hv
  have hm (p : Stage i) : p.val ∈ c.1 := hr.mem (by rw [hw.2.1]; exact p.isLt.le)
  have hl (p : Stage i) (j : Job i) := ho _ (hm p) p.isLt _ (hj.mem j.isLt.le) j.isLt
  let σ : Schedule i := fun p j => (cell c.2.1 p j).1
  let a : Schedule i := fun p j => (cell c.2.1 p j).2.2
  have he (p : Stage i) (j : Job i) :
      σ p j + FlowShopScheduling.len i.1 p j = (cell c.2.1 p j).2.1 := (hl p j).2.1
  have sep (p : Stage i) (j : Job i) (q : Stage i) (k : Job i)
      (hne : (p, j) ≠ (q, k)) (ha : a p j = a q k) :
      σ p j ≠ σ q k ∧ (σ p j + FlowShopScheduling.len i.1 p j ≤ σ q k ∨
        σ q k + FlowShopScheduling.len i.1 q k ≤ σ p j) := by
    rw [he, he]
    rcases (hl p j).2.2.2.2 _ (hm q) q.isLt _ (hj.mem k.isLt.le) k.isLt with e | e | e
    · exact (hne (Prod.ext (Fin.ext e.1) (Fin.ext e.2))).elim
    · exact (e ha).elim
    · exact e
  refine ⟨hw, σ, a, ⟨fun p j => (hl p j).1, fun p j q k hne ha => (sep p j q k hne ha).2,
    ?_⟩, fun p j q k hne ha => (sep p j q k hne ha).1, ?_⟩
  · intro p hp j
    rw [he]
    exact (hl p j).2.2.1 _ (hm ⟨_, hp⟩) hp rfl
  · intro p hp
    have hs (n : ℕ) (hn : n ≤ i.1.2.1.length) : cost c.2.1 p n = c.2.2.getD n 0 := by
      induction n with
      | zero => simpa [cost] using hz.symm
      | succ n ih =>
        rw [cost, Finset.sum_range_succ, ← cost, ih (by omega)]
        exact (hl p ⟨n, hn⟩).2.2.2.1 hp _ (hj.mem hn) rfl
    simp_rw [he]
    rw [Fin.sum_univ_eq_sum_range (fun j => (cell c.2.1 p j).2.1), ← cost, hs _ le_rfl]
    exact hb _ (hj.mem le_rfl) rfl

/-! ### Building a certificate -/

private def scheduleTable {i : Inst} (σ a : Schedule i) : Table :=
  List.ofFn fun p => List.ofFn fun j => (σ p j, σ p j + FlowShopScheduling.len i.1 p j, a p j)

private theorem cell_table {i : Inst} (σ a : Schedule i) (p : Stage i) (j : Job i) :
    cell (scheduleTable σ a) p j = (σ p j, σ p j + FlowShopScheduling.len i.1 p j, a p j) := by
  simp [cell, scheduleTable, p.isLt, j.isLt]

private def certificate {i : Inst} (σ a : Schedule i) : Cert :=
  let t := scheduleTable σ a
  (List.range (max i.1.1 i.1.2.1.length + 1), t,
    List.ofFn fun n : Fin (i.1.2.1.length + 1) => cost t (i.1.1 - 1) n)

private theorem prefix_eq {i : Inst} (σ a : Schedule i) {n : ℕ} (hn : n ≤ i.1.2.1.length) :
    (certificate σ a).2.2.getD n 0 = cost (scheduleTable σ a) (i.1.1 - 1) n := by
  simp only [certificate, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    dite_eq_left (Nat.lt_succ_of_le hn), Option.getD_some]

private theorem cost_last {i : Inst} (σ a : Schedule i) (p : Stage i) (hp : p.val + 1 = i.1.1) :
    cost (scheduleTable σ a) (i.1.1 - 1) i.1.2.1.length =
      ∑ j, (σ p j + FlowShopScheduling.len i.1 p j) := by
  rw [show i.1.1 - 1 = p.val by omega, cost, ← Fin.sum_univ_eq_sum_range]
  simp only [cell_table]

private theorem complete {i : Inst} {σ a : Schedule i} (hw : WellFormed i)
    (ha : IsMPMFlowShopSchedule i σ a)
    (hd : ∀ p j q k, (p, j) ≠ (q, k) → a p j = a q k → σ p j ≠ σ q k)
    (hb : ∀ p : Stage i, p.val + 1 = i.1.1 →
      ∑ j, (σ p j + FlowShopScheduling.len i.1 p j) ≤ i.1.2.2) :
    check i (certificate σ a) := by
  have hc (l : List (List ℕ)) (h : l.length ≤ max i.1.1 i.1.2.1.length) :
      covers (certificate σ a).1 l := by
    refine ⟨List.mem_range.mpr (by omega), fun j _ hj => ⟨j + 1, List.mem_range.mpr ?_, rfl⟩⟩
    omega
  have hr := hc i.2 (by rw [hw.2.1]; exact le_max_left _ _)
  refine ⟨hr, hc _ (le_max_right _ _), (valid_iff hr).mpr hw, ?_, ?_, ?_⟩
  · rw [prefix_eq σ a (Nat.zero_le _)]
    simp [cost]
  · rintro n _ rfl
    have hpos := hw.1.1
    let p : Stage i := ⟨i.1.1 - 1, by omega⟩
    have hp : p.val + 1 = i.1.1 := by dsimp [p]; omega
    rw [prefix_eq σ a le_rfl, cost_last σ a p hp]
    exact hb p hp
  · intro p _ hp j _ hj
    let P : Stage i := ⟨p, hp⟩
    let J : Job i := ⟨j, hj⟩
    dsimp only [localCheck]
    have entry (q k : ℕ) (hq : q < i.1.1) (hk : k < i.1.2.1.length) :
        cell (certificate σ a).2.1 q k = (σ ⟨q, hq⟩ ⟨k, hk⟩,
          σ ⟨q, hq⟩ ⟨k, hk⟩ + FlowShopScheduling.len i.1 ⟨q, hq⟩ ⟨k, hk⟩, a ⟨q, hq⟩ ⟨k, hk⟩) :=
      cell_table σ a ⟨q, hq⟩ ⟨k, hk⟩
    rw [entry p j hp hj]
    refine ⟨ha.1 P J, rfl, ?_, ?_, ?_⟩
    · rintro q _ hq rfl
      rw [entry _ _ hq hj]
      exact ha.2.2 P hq J
    · rintro hlast k _ rfl
      rw [prefix_eq σ a hj.le, prefix_eq σ a hj, cost, cost, Finset.sum_range_succ,
        show i.1.1 - 1 = p by omega]
      exact congrArg (fun u : Cell => (∑ k ∈ Finset.range j, (cell (scheduleTable σ a) p k).2.1) +
        u.2.1) (entry p j hp hj).symm
    · intro q _ hq k _ hk
      rw [entry q k hq hk]
      let Q : Stage i := ⟨q, hq⟩
      let K : Job i := ⟨k, hk⟩
      by_cases e : (P, J) = (Q, K)
      · exact Or.inl ⟨congrArg (fun z => z.1.val) e, congrArg (fun z => z.2.val) e⟩
      by_cases m : a P J = a Q K
      · exact Or.inr (Or.inr ⟨hd P J Q K e m, ha.2.1 P J Q K e m⟩)
      · exact Or.inr (Or.inl m)

/-! ### Certificate length -/

private theorem tableSize {A : Type} [BitstringEncoding A] {n y b : ℕ} (f : Fin n → A)
    (hn : n ≤ y) (hf : ∀ j, (bitEncode (f j)).length ≤ b) :
    (bitEncode (List.ofFn f)).length ≤ y * (2 * b + 1) := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ hn)
  induction n with
  | zero => simp only [List.ofFn_zero, Nat.zero_mul]; exact le_rfl
  | succ n ih =>
    have ht := ih (fun j => f j.succ) (by omega) (fun j => hf j.succ)
    have hh := hf 0
    rw [List.ofFn_succ]
    change (delimit (bitEncode (f 0)) ++ bitEncode (List.ofFn fun j : Fin n => f j.succ)).length ≤ _
    rw [List.length_append, length_delimit, Nat.succ_mul n]
    omega

private theorem inputBounds {x : List Bool} {i : Inst} (hx : bitDecode x = some i)
    (hw : WellFormed i) : i.1.1 ≤ x.length ∧ i.1.2.1.length ≤ x.length ∧
      i.1.2.2.size ≤ x.length + 1 := by
  have hr := decoded_snd_list_length_le hx
  rw [hw.2.1] at hr
  obtain ⟨s, _, rfl, hs, _⟩ := decoded_pair_parts hx
  have hj := decoded_middle_list_length_le hs
  obtain ⟨_, v, rfl, _, hv⟩ := decoded_pair_parts hs
  obtain ⟨_, b, rfl, _, hb⟩ := decoded_pair_parts hv
  have e : decodeNat b = i.1.2.2 := Option.some.inj hb
  have he := length_normalizeNat_le b
  rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat, e] at he
  refine ⟨hr, hj.trans ?_, he.trans ?_⟩ <;> simp only [List.length_append, length_delimit] <;> omega

private theorem finishBound {i : Inst} {σ a : Schedule i} (ha : IsMPMFlowShopSchedule i σ a)
    (hb : ∀ p : Stage i, p.val + 1 = i.1.1 →
      ∑ j, (σ p j + FlowShopScheduling.len i.1 p j) ≤ i.1.2.2) (p : Stage i) (j : Job i) :
    σ p j + FlowShopScheduling.len i.1 p j ≤ i.1.2.2 := by
  have hp := p.isLt
  have h (m : ℕ) (hm : m ≤ i.1.1 - 1) :
      σ ⟨m, by omega⟩ j + FlowShopScheduling.len i.1 ⟨m, by omega⟩ j ≤ i.1.2.2 := by
    induction hm using Nat.decreasingInduction with
    | self =>
      let q : Stage i := ⟨i.1.1 - 1, by omega⟩
      refine le_trans ?_ (hb q (by dsimp [q]; omega))
      exact Finset.single_le_sum (f := fun k => σ q k + FlowShopScheduling.len i.1 q k)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    | of_succ k hk ih =>
      exact (ha.2.2 ⟨k, by omega⟩ (by simp; omega) j).trans ((Nat.le_add_right _ _).trans ih)
  exact h p (by omega)

private theorem certBound {x : List Bool} {i : Inst} {σ a : Schedule i}
    (hx : bitDecode x = some i) (hw : WellFormed i) (ha : IsMPMFlowShopSchedule i σ a)
    (hb : ∀ p : Stage i, p.val + 1 = i.1.1 →
      ∑ j, (σ p j + FlowShopScheduling.len i.1 p j) ≤ i.1.2.2) :
    (bitEncode (certificate σ a)).length ≤ 73 * (x.length + 1) ^ 3 := by
  obtain ⟨hr, hj, hk⟩ := inputBounds hx hw
  -- With y = |x| + 1 each scalar needs at most y bits. Each list frame doubles its
  -- payload and adds one bit, so a cell costs at most 5y + 2 bits before framing.
  let y := x.length + 1
  have hy : 1 ≤ y := by omega
  have hR := bounded_nat_list_encode_length_le (List.range (max i.1.1 i.1.2.1.length + 1)) y
    (by rw [List.length_range]; omega) (fun j hj => (List.mem_range.mp hj).trans_le (by omega))
  have hT : (bitEncode (scheduleTable σ a)).length ≤ y * (2 * (y * (2 * (5 * y + 2) + 1)) + 1) := by
    apply tableSize _ (by omega)
    intro p
    apply tableSize _ (by omega)
    intro j
    have he := finishBound ha hb p j
    have hf := (Nat.size_le_size he).trans hk
    have hs := (Nat.size_le_size ((Nat.le_add_right _ _).trans he)).trans hk
    have hp : p.val < i.2.length := by rw [hw.2.1]; exact p.isLt
    have hm := ha.1 p j
    rw [machineSet, List.getD_eq_getElem _ _ hp] at hm
    have hm' := (hw.2.2.1 _ (List.getElem_mem hp)).2 _ hm
    have hma := Nat.size_le_size (show a p j ≤ 1 by omega)
    change (a p j).size ≤ 1 at hma
    change (delimit (bitEncode (σ p j)) ++ bitEncode
      (σ p j + FlowShopScheduling.len i.1 p j, a p j)).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.bitEncode_pair_nat_length]
    dsimp only
    omega
  have hS : (bitEncode (certificate σ a).2.2).length ≤ y * (2 * y + 1) := by
    have hpos := hw.1.1
    let p : Stage i := ⟨i.1.1 - 1, by omega⟩
    have hp : p.val + 1 = i.1.1 := by dsimp [p]; omega
    apply tableSize _ (by omega)
    intro n
    rw [BinaryNatEncoding.length_bitEncode]
    apply le_trans _ hk
    apply Nat.size_le_size
    refine le_trans ?_ ((cost_last σ a p hp).trans_le (hb p hp))
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_of_lt_succ n.isLt))
  change (delimit (bitEncode (certificate σ a).1) ++
    (delimit (bitEncode (scheduleTable σ a)) ++ bitEncode (certificate σ a).2.2)).length ≤ _
  simp only [List.length_append, length_delimit]
  change (bitEncode (certificate σ a).1).length ≤ _ at hR
  have h₂ : y ≤ y * y := Nat.le_mul_of_pos_right _ hy
  have h₃ : y * y ≤ y * y * y := Nat.le_mul_of_pos_right _ hy
  change _ ≤ 73 * y ^ 3
  nlinarith only [hR, hT, hS, hy, h₂, h₃]

/-- **MULTI-PURPOSE MACHINE FLOW SHOP WITH TWO MACHINES TO MINIMIZE TOTAL COMPLETION TIME
(`FMPM2||∑ Cᵢ`) belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem mpmFlowShopTwoMachinesMeanFlowTime_mem_NP :
    mpmFlowShopTwoMachinesMeanFlowTimeDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨v, pv, hv⟩ := verifier
  refine ⟨Polynomial.C 73 * (Polynomial.X + 1) ^ 3, v, pv, fun x => ?_⟩
  constructor
  · intro h
    cases hx : bitDecode (α := Inst) x with
    | none => simp [mpmFlowShopTwoMachinesMeanFlowTimeDec, hx] at h
    | some i =>
      simp only [mpmFlowShopTwoMachinesMeanFlowTimeDec, hx, decide_eq_true_eq] at h
      obtain ⟨hw, σ, a, ha, hd, hb⟩ := h
      refine ⟨bitEncode (certificate σ a), by simpa using certBound hx hw ha hb, ?_⟩
      exact (hv _ _).mpr ⟨i, _, hx, bitDecode_bitEncode _, complete hw ha hd hb⟩
  · rintro ⟨w, _, h⟩
    obtain ⟨i, c, hx, _, hc⟩ := (hv _ _).mp h
    simp only [mpmFlowShopTwoMachinesMeanFlowTimeDec, hx, decide_eq_true_eq]
    exact sound hc

end MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesMeanFlowTime
