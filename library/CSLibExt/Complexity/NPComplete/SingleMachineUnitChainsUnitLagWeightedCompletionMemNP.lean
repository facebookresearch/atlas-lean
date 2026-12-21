/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SingleMachineUnitChainsUnitLagWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Weighted completion time for unit jobs in chains with unit lags on one machine is in NP

Keep only the time slots at which a job starts or finishes. This preserves both strict
order and gaps of at least two, even for jobs of weight zero. The certificate supplies
indices for bounded loops, the compressed starts and the successive partial sums. The
verifier checks local equations using binary addition and multiplication.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SingleMachineUnitChainsUnitLagWeightedCompletion

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw polyDecode polyEncode)
open SingleMachineChainsTimeLagMakespan (SingleMachineChainsTimeLagMakespanInstance)
open Finset

private abbrev Inst := SingleMachineChainsTimeLagMakespanInstance
private abbrev Bits := List Bool

-- Closure under successor up to the length makes the loop exhaustive. No bound on the
-- numeric value of an untrusted index is needed to run the loop.
private def visit (u l : List ℕ) (P : ℕ → Prop) : Prop :=
  0 ∈ u ∧ ∀ j ∈ u, j < l.length → j + 1 ∈ u ∧ P j

private theorem visit.sound {u l : List ℕ} {P : ℕ → Prop} (h : visit u l P) :
    ∀ j < l.length, P j := by
  have mem : ∀ j ≤ l.length, j ∈ u := by
    intro j
    induction j with
    | zero => exact fun _ => h.1
    | succ j ih => exact fun hj => (h.2 j (ih (by omega)) hj).1
  exact fun j hj => (h.2 j (mem j hj.le) hj).2

private theorem visit.range {n : ℕ} {l : List ℕ} {P : ℕ → Prop} (hl : l.length ≤ n)
    (h : ∀ j < l.length, P j) : visit (List.range (n + 1)) l P := by
  exact ⟨List.mem_range.mpr (by omega), fun j _ hj =>
    ⟨List.mem_range.mpr (by omega), h j hj⟩⟩

private def distinct (u l a : List ℕ) : Prop :=
  visit u l fun j => visit u l fun k => a.getD j 0 = a.getD k 0 → j = k

-- Here `f` is the concatenation of the chains `cs`. The initial subtotal need not
-- equal zero: a positive offset only makes the budget test stricter.
private def check (w f : List ℕ) (cs : List (List ℕ)) (lag K : ℕ) (u s t : List ℕ) : Prop :=
  lag = 1 ∧ distinct u f f ∧ (∀ j ∈ f, j < w.length) ∧ distinct u w s ∧
  (∀ c ∈ cs, visit u c fun k => k + 1 < c.length →
    s.getD (c.getD k 0) 0 + 2 ≤ s.getD (c.getD (k + 1) 0) 0) ∧
  visit u w fun j =>
    t.getD j 0 + w.getD j 0 * (s.getD j 0 + 1) = t.getD (j + 1) 0 ∧ t.getD (j + 1) 0 ≤ K

private theorem sound {i : Inst} {u s t : List ℕ}
    (h : check i.1 i.2.1.flatten i.2.1 i.2.2.1 i.2.2.2 u s t) :
    WellFormed i ∧ SingleMachineUnitChainsUnitLagWeightedCompletionFeasible i := by
  obtain ⟨hl, hd, hb, hs, hc, ht⟩ := h
  refine ⟨⟨⟨List.nodup_iff_injective_getElem.mpr ?_, hb⟩, hl⟩, fun j => s.getD j 0,
    ⟨?_, fun _ _ hlt => hlt⟩, ?_, ?_⟩
  · intro a b he
    apply Fin.ext
    apply (hd.sound a a.isLt).sound b b.isLt
    rwa [List.getD_eq_getElem _ _ a.isLt, List.getD_eq_getElem _ _ b.isLt]
  · exact fun a b he => Fin.ext ((hs.sound a a.isLt).sound b b.isLt he)
  · intro c hmem k hk
    rw [hl]
    exact (hc c hmem).sound k (by omega) hk
  · have aux : ∀ n ≤ i.1.length,
        (∑ j ∈ Finset.range n, weight i j * (s.getD j 0 + 1)) ≤ t.getD n 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        intro hn
        rw [sum_range_succ, ← (ht.sound n hn).1]
        exact Nat.add_le_add_right (ih (by omega)) _
    cases hn : i.1.length with
    | zero => simp
    | succ n => exact (aux _ (by omega)).trans (ht.sound n (by omega)).2

-- Counting retained slots strictly before a time never increases it.
private theorem compress (n : ℕ) (S : ℕ → ℕ) :
    ∃ R : ℕ → ℕ, (∀ j, R j ≤ 2 * n) ∧ (∀ j, R j ≤ S j) ∧
      (∀ j < n, ∀ k, S j < S k → R j < R k) ∧
      ∀ j < n, ∀ k, S j + 2 ≤ S k → R j + 2 ≤ R k := by
  let A := (Finset.range n).image S ∪ (Finset.range n).image (fun j => S j + 1)
  let r := fun t => (A.filter (· < t)).card
  have step {a b : ℕ} (ha : a ∈ A) (hab : a < b) : r a < r b := by
    apply card_lt_card
    refine ⟨fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.trans hab⟩,
      fun h => (lt_irrefl a) (mem_filter.mp (h (mem_filter.mpr ⟨ha, hab⟩))).2⟩
  have keep (j) (hj : j < n) : S j ∈ A :=
    mem_union_left _ (mem_image_of_mem S (mem_range.mpr hj))
  refine ⟨fun j => r (S j), fun j => ?_, fun j => ?_, fun j hj _ => step (keep j hj), ?_⟩
  · apply (card_filter_le _ _).trans
    apply (card_union_le _ _).trans
    simpa [two_mul] using Nat.add_le_add
      (card_image_le (s := Finset.range n) (f := S))
      (card_image_le (s := Finset.range n) (f := fun j => S j + 1))
  · exact (card_le_card (t := Finset.range (S j)) fun _ h =>
      mem_range.mpr (mem_filter.mp h).2).trans (card_range _).le
  · intro j hj k h
    have he : S j + 1 ∈ A := mem_union_right _ (mem_image_of_mem (fun j => S j + 1)
      (mem_range.mpr hj))
    exact Nat.lt_of_le_of_lt (step (keep j hj) (Nat.lt_succ_self _)) (step he h)

private def column (n : ℕ) (g : ℕ → ℕ) := (List.range n).map g

private theorem entry {j n : ℕ} (g : ℕ → ℕ) (h : j < n) : (column n g).getD j 0 = g j := by
  rw [column, List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.getElem_range]

private theorem complete {i : Inst} (hw : WellFormed i)
    (hf : SingleMachineUnitChainsUnitLagWeightedCompletionFeasible i) :
    ∃ s t : ℕ → ℕ, (∀ j, s j ≤ 2 * i.1.length) ∧ (∀ j ≤ i.1.length, t j ≤ i.2.2.2) ∧
      check i.1 i.2.1.flatten i.2.1 i.2.2.1 i.2.2.2 (List.range (i.1.length + 1))
        (column i.1.length s) (column (i.1.length + 1) t) := by
  obtain ⟨S, hS, hc, hK⟩ := hf
  obtain ⟨s, hs, hle, hstrict, hgap⟩ := compress i.1.length S
  let t := fun n => ∑ j ∈ Finset.range n, weight i j * (s j + 1)
  have ht (j) (hj : j ≤ i.1.length) : t j ≤ i.2.2.2 :=
    (sum_le_sum_of_subset (range_mono hj)).trans ((sum_le_sum fun k _ =>
      Nat.mul_le_mul_left (weight i k) (Nat.add_le_add_right (hle k) 1)).trans hK)
  have hlen : i.2.1.flatten.length ≤ i.1.length := by
    simpa using hw.1.1.length_le_of_subset (l₂ := List.range i.1.length)
      (fun j hj => List.mem_range.mpr (hw.1.2 j hj))
  refine ⟨s, t, hs, ht, hw.2, visit.range hlen fun j hj => visit.range hlen fun k hk => ?_,
    hw.1.2, visit.range le_rfl fun j hj => visit.range le_rfl fun k hk => ?_, ?_,
    visit.range le_rfl fun j hj => ?_⟩
  · rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk]
    exact fun h => congrArg Fin.val (List.nodup_iff_injective_getElem.mp hw.1.1
      (a₁ := ⟨j, hj⟩) (a₂ := ⟨k, hk⟩) h)
  · rw [entry s hj, entry s hk]
    intro h
    rcases lt_trichotomy (S j) (S k) with hl | he | hg
    · exact ((hstrict j hj k hl).ne h).elim
    · exact congrArg Fin.val (hS.1 (a₁ := ⟨j, hj⟩) (a₂ := ⟨k, hk⟩) he)
    · exact ((hstrict k hk j hg).ne h.symm).elim
  · intro c hm
    refine visit.range ((List.sublist_flatten_of_mem hm).length_le.trans hlen) fun k hk h => ?_
    have hj (a) (ha : a < c.length) : c.getD a 0 < i.1.length := by
      rw [List.getD_eq_getElem _ _ ha]
      exact hw.1.2 _ (List.mem_flatten.mpr ⟨c, hm, List.getElem_mem ha⟩)
    rw [entry s (hj k hk), entry s (hj _ h)]
    apply hgap _ (hj k hk)
    simpa only [hw.2] using hc c hm k h
  · rw [entry s hj, entry t (by omega), entry t (by omega)]
    exact ⟨(sum_range_succ _ j).symm, ht _ hj⟩

/-! ### Computing the checks on arbitrary payloads -/

-- Interpret malformed columns as empty. The instance has a separate decoding guard;
-- the certificate is used only through these total functions.
private def frames (x : Bits) := (undelimitBlocks x).getD []
private def values (x : Bits) := (frames x).map decodeNat

open Classical in
private noncomputable def yes (p : Prop) := decide p

private def Fast (P : Bits → Prop) := IsPolyTime (fun z => yes (P z))
private def Bin (a : Bits → ℕ) := IsPolyTime (fun z => encodeNat (a z))
private def Col (l : Bits → List ℕ) := ∃ x : Bits → Bits, IsPolyTime x ∧ ∀ z, values (x z) = l z

variable {a b : Bits → ℕ} {l u : Bits → List ℕ} {P Q : Bits → Prop}

private theorem Fast.and (hp : Fast P) (hq : Fast Q) : Fast fun z => P z ∧ Q z := by
  unfold Fast at *
  convert IsPolyTime.combine Bool.and hp hq using 2 with z
  rw [Bool.eq_iff_iff]
  simp [yes]

private theorem Fast.imp (hp : Fast P) (hq : Fast Q) : Fast fun z => P z → Q z := by
  unfold Fast at *
  convert IsPolyTime.combine Bool.or (polyNotB hp) hq using 2 with z
  rw [Bool.eq_iff_iff]
  simp [yes, imp_iff_not_or]

private theorem Bin.val {x : Bits → Bits} (h : IsPolyTime x) : Bin fun z => decodeNat (x z) := by
  simpa only [Bin, Function.comp_def, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    using h.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat

private theorem Bin.const (n : ℕ) : Bin fun _ => n := polyConst _

private theorem Bin.add (ha : Bin a) (hb : Bin b) : Bin fun z => a z + b z := by
  unfold Bin at *
  simpa only [decode_encodeNat] using polyEncodeAdd ha hb

private theorem Bin.mul (ha : Bin a) (hb : Bin b) : Bin fun z => a z * b z := by
  unfold Bin at *
  simpa only [decode_encodeNat] using polyEncodeMul ha hb

private theorem Bin.eq (ha : Bin a) (hb : Bin b) : Fast fun z => a z = b z := by
  unfold Bin at *
  unfold Fast
  convert polyNatEq ha hb using 2 with z
  rw [Bool.eq_iff_iff]
  simp [yes, decode_encodeNat]

private theorem Bin.le (ha : Bin a) (hb : Bin b) : Fast fun z => a z ≤ b z := by
  unfold Bin at *
  unfold Fast
  convert polyNotB (polyNatLt hb ha) using 2 with z
  rw [Bool.eq_iff_iff]
  simp [yes, decode_encodeNat]

private theorem Col.first (h : Col l) : Col fun z => l (firstFrame z) := by
  obtain ⟨x, hx, he⟩ := h
  exact ⟨_, polyFirstFrame.comp hx, fun z => he (firstFrame z)⟩

private theorem Col.read (h : Col l) (ha : Bin a) : Bin fun z => (l z).getD (a z) 0 := by
  obtain ⟨x, hx, he⟩ := h
  unfold Bin at ha ⊢
  have hr := Bin.val (polyFrameAt ha hx)
  unfold Bin at hr
  convert hr using 2 with z
  dsimp only
  rw [← he, values, show 0 = decodeNat [] from rfl, List.getD_map, frameAt, decode_encodeNat]
  unfold frames
  cases undelimitBlocks (x z) <;> simp

private theorem Col.bound (h : Col l) (ha : Bin a) : Fast fun z => a z < (l z).length := by
  obtain ⟨x, hx, he⟩ := h
  unfold Bin at ha
  unfold Fast
  convert polyFrameLt ha hx using 2 with z
  dsimp only
  rw [← he, values, frames, frameLt]
  rw [Bool.eq_iff_iff]
  cases undelimitBlocks (x z) <;> simp [yes, decode_encodeNat]

private theorem Col.mem (h : Col l) (ha : Bin a) : Fast fun z => a z ∈ l z := by
  obtain ⟨x, hx, he⟩ := h
  unfold Bin at ha
  unfold Fast
  convert polyAnyF (P := fun c j => decide (decodeNat j = decodeNat c))
    (polyNatEq polyAfterFrame polyFirstFrame) ha hx using 2 with z
  dsimp only
  rw [← he, values, frames, anyF]
  rw [Bool.eq_iff_iff]
  cases undelimitBlocks (x z) <;> simp [yes, decode_encodeNat]

-- Negate an existential search so that a failed frame parse gives a vacuous universal.
private theorem each {α : Type} (g : Bits → α) {x : Bits → Bits} (hx : IsPolyTime x)
    {R : Bits → α → Prop} (hr : Fast fun z => R (firstFrame z) (g (afterFrame z))) :
    Fast fun z => ∀ i ∈ (frames (x z)).map g, R z i := by
  have hid : IsPolyTime (fun z : Bits => z) := polyDecode polyEncode
  unfold Fast at *
  convert polyNotB (polyAnyF (P := fun c j => !yes (R c (g j))) (polyNotB hr) hid hx)
    using 2 with z
  dsimp only
  unfold frames anyF
  rw [Bool.eq_iff_iff]
  cases undelimitBlocks (x z) <;> simp [yes]

private theorem Col.all (h : Col l) {R : Bits → ℕ → Prop}
    (hr : Fast fun z => R (firstFrame z) (decodeNat (afterFrame z))) :
    Fast fun z => ∀ j ∈ l z, R z j := by
  obtain ⟨x, hx, he⟩ := h
  simpa only [← he, values] using each decodeNat hx (R := R) hr

private theorem loop (hu : Col u) (hl : Col l) {R : Bits → ℕ → Prop}
    (hr : Fast fun z => R (firstFrame z) (decodeNat (afterFrame z))) :
    Fast fun z => visit (u z) (l z) (R z) := by
  have j := Bin.val polyAfterFrame
  exact (hu.mem (.const 0)).and (hu.all (R := fun z k => k < (l z).length →
    k + 1 ∈ u z ∧ R z k) ((hl.first.bound j).imp ((hu.first.mem (j.add (.const 1))).and hr)))

private theorem polyDistinct {v : Bits → List ℕ} (hu : Col u) (hl : Col l) (hv : Col v) :
    Fast fun z => distinct (u z) (l z) (v z) := by
  unfold distinct
  apply loop hu hl
  apply loop hu.first hl.first
  have j := Bin.val (polyFirstFrame.comp polyAfterFrame)
  have k := Bin.val polyAfterFrame
  exact ((hv.first.first.read j).eq (hv.first.first.read k)).imp (j.eq k)

private theorem polyCheck {w f s t : Bits → List ℕ} {cs : Bits → Bits} {lag K : Bits → ℕ}
    (hw : Col w) (hf : Col f) (hc : IsPolyTime cs) (hl : Bin lag) (hk : Bin K)
    (hu : Col u) (hs : Col s) (ht : Col t) :
    Fast fun z => check (w z) (f z) ((frames (cs z)).map values)
      (lag z) (K z) (u z) (s z) (t z) := by
  have j := Bin.val polyAfterFrame
  have next := j.add (.const 1)
  unfold check
  refine (hl.eq (.const 1)).and ((polyDistinct hu hf hf).and
    ((hf.all (R := fun z k => k < (w z).length) (hw.first.bound j)).and
      ((polyDistinct hu hw hs).and (Fast.and ?_ ?_))))
  · apply each values hc
    have c : Col fun z => values (afterFrame z) := ⟨_, polyAfterFrame, fun _ => rfl⟩
    apply loop hu.first c
    exact (c.first.bound next).imp
      (((hs.first.first.read (c.first.read j)).add (.const 2)).le
        (hs.first.first.read (c.first.read next)))
  · apply loop hu hw
    have cost := (hw.first.read j).mul ((hs.first.read j).add (.const 1))
    exact (((ht.first.read j).add cost).eq (ht.first.read next)).and
      ((ht.first.read next).le (show Bin (fun z => K (firstFrame z)) from polyFirstFrame.comp hk))

private noncomputable def verify (q : Bits × Bits) : Bool :=
  let cs := firstFrame (afterFrame q.1)
  let lk := afterFrame (afterFrame q.1)
  (bitDecode (α := Inst) q.1).isSome && yes (check (values (firstFrame q.1))
    (values (unframeBits cs)) ((frames cs).map values) (decodeNat (firstFrame lk))
    (decodeNat (afterFrame lk)) (values (firstFrame q.2)) (values (firstFrame (afterFrame q.2)))
    (values (afterFrame (afterFrame q.2))))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp hu
  have c := polyAfterFrame.comp hu
  have chains := (x.comp polyAfterFrame).comp polyFirstFrame
  have lk := (x.comp polyAfterFrame).comp polyAfterFrame
  have col : ∀ {g : Bits → Bits}, IsPolyTime g → Col (fun z => values (g z)) :=
    fun {g} hg => ⟨g, hg, fun _ => rfl⟩
  have h := polyCheck (col (x.comp polyFirstFrame)) (col (chains.comp hu)) chains
    (.val (lk.comp polyFirstFrame)) (.val (lk.comp polyAfterFrame)) (col (c.comp polyFirstFrame))
    (col ((c.comp polyAfterFrame).comp polyFirstFrame))
    (col ((c.comp polyAfterFrame).comp polyAfterFrame))
  have l := polyDecodable_list polyDecodable_nat
  have d : PolyDecodable Inst := polyDecodable_prod l (polyDecodable_prod (polyDecodable_list l)
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  unfold Fast at h
  refine polyFromRaw (IsPolyTime.combine Bool.and (d _ x) h) ?_
  rintro ⟨X, C⟩
  have hh : bitEncode (X, C) = delimit (bitEncode X) ++ bitEncode C := rfl
  simp only [hh, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### Decoding and bounding the witness -/

private theorem values_eq {x : Bits} {l : List ℕ} (h : bitDecode x = some l) : values x = l := by
  rw [decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  simp [values, frames, hb]

-- Recover both the individual chains and the flattened column from the same raw frames.
private theorem chains_eq {x : Bits} {cs : List (List ℕ)} (h : bitDecode x = some cs) :
    (frames x).map values = cs ∧ values (unframeBits x) = cs.flatten := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some cs at h
  obtain ⟨bs, hb, hd⟩ := Option.bind_eq_some_iff.mp h
  have aux : bs.map values = cs ∧ ∃ ps : List Bits,
      unframeBits (bs.map delimit).flatten = (ps.map delimit).flatten ∧
      ps.map decodeNat = cs.flatten := by
    have rel := List.mapM_eq_some_iff_forall₂.mp hd
    clear h hb hd
    induction rel with
    | nil => exact ⟨rfl, [], by simp [unframeBits], rfl⟩
    | @cons b c bs cs hc _ ih =>
      obtain ⟨he, ps, hp, hm⟩ := ih
      refine ⟨by rw [List.map_cons, values_eq hc, he], ?_⟩
      rw [decode_list_nat] at hc
      obtain ⟨qs, hq, rfl⟩ := Option.map_eq_some_iff.mp hc
      refine ⟨qs ++ ps, ?_, by rw [List.map_append, hm, List.flatten_cons]⟩
      rw [List.map_cons, List.flatten_cons, unframeBits, blocks_frame, ← unframeBits, hp,
        List.map_append, List.flatten_append]
      simp only [List.nil_append, List.append_nil, List.flatMap_singleton', blocks_decode_sound hq]
  obtain ⟨he, ps, hp, hm⟩ := aux
  refine ⟨by simpa only [frames, hb, Option.getD_some] using he, ?_⟩
  rw [blocks_decode_sound hb, hp, values, frames, undelimitBlocks_flatten_delimit]
  exact hm

private theorem verify_iff {x : Bits} {i : Inst} (h : bitDecode x = some i) (c : Bits) :
    verify (x, c) = true ↔ check i.1 i.2.1.flatten i.2.1 i.2.2.1 i.2.2.2
      (values (firstFrame c)) (values (firstFrame (afterFrame c)))
      (values (afterFrame (afterFrame c))) := by
  obtain ⟨w, cs, lag, K⟩ := i
  obtain ⟨hw, hr⟩ := decode_pair_fields h
  obtain ⟨hc, hlk⟩ := decode_pair_fields hr
  obtain ⟨hl, hk⟩ := decode_pair_fields hlk
  obtain ⟨hc₁, hc₂⟩ := chains_eq hc
  simp only [verify, h, Option.isSome_some, Bool.true_and, yes, decide_eq_true_eq,
    values_eq hw, hc₁, hc₂, show decodeNat _ = lag from Option.some.inj hl,
    show decodeNat _ = K from Option.some.inj hk]

private def cert (n : ℕ) (s t : ℕ → ℕ) : Bits :=
  delimit (bitEncode (List.range (n + 1))) ++
    (delimit (bitEncode (column n s)) ++ bitEncode (column (n + 1) t))

private theorem short {x : Bits} {i : Inst} (h : bitDecode x = some i) {s t : ℕ → ℕ}
    (hs : ∀ j, s j ≤ 2 * i.1.length) (ht : ∀ j ≤ i.1.length, t j ≤ i.2.2.2) :
    (cert i.1.length s t).length ≤ 5 * ((x.length + 1) * (4 * (x.length + 1) + 1)) + 2 := by
  have hn := decoded_fst_list_length_le (as := i.1) (b := i.2) h
  have hk : i.2.2.2.size ≤ x.length + 1 := by
    obtain ⟨w, cs, lag, K⟩ := i
    have hd := (decode_pair_fields (decode_pair_fields (decode_pair_fields h).2).2).2
    have he := Cslib.Complexity.FramedCNF.length_normalizeNat_le
      (afterFrame (afterFrame (afterFrame x)))
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      show decodeNat _ = K from Option.some.inj hd, BinaryNatEncoding.length_encodeNat] at he
    exact he.trans (Nat.add_le_add_right ((length_afterFrame_le _).trans
      ((length_afterFrame_le _).trans (length_afterFrame_le x))) 1)
  have bound (l : List ℕ) (hl : l.length ≤ x.length + 1)
      (ha : ∀ a ∈ l, a.size ≤ 2 * (x.length + 1)) :
      (bitEncode l).length ≤ (x.length + 1) * (4 * (x.length + 1) + 1) := by
    exact (list_nat_encode_length_le l _ ha).trans (Nat.mul_le_mul hl (by omega))
  have hu := bound (List.range (i.1.length + 1)) (by simp; omega) (by
    intro a ha
    have := List.mem_range.mp ha
    exact (Nat.size_le.mpr (Nat.lt_two_pow_self (n := a))).trans (by omega))
  have hv := bound (column i.1.length s) (by simp [column]; omega) (by
    intro a ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
    exact (Nat.size_le.mpr (Nat.lt_two_pow_self (n := s j))).trans ((hs j).trans (by omega)))
  have hw := bound (column (i.1.length + 1) t) (by simp [column]; omega) (by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
    exact (Nat.size_le_size (ht j (Nat.le_of_lt_succ (List.mem_range.mp hj)))).trans (by omega))
  simp only [cert, List.length_append, length_delimit]
  omega

/-- **`1|chains(1);p_i=1|Σw_iC_i` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem singleMachineUnitChainsUnitLagWeightedCompletion_mem_NP :
    singleMachineUnitChainsUnitLagWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  let B : Polynomial ℕ := Polynomial.X + 1
  refine ⟨5 * (B * (4 * B + 1)) + 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [singleMachineUnitChainsUnitLagWeightedCompletionDec, verify, hx]
  | some i =>
    simp only [singleMachineUnitChainsUnitLagWeightedCompletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨s, t, hs, ht, hc⟩ := complete hw hf
      refine ⟨cert i.1.length s t, by simpa [B] using short hx hs ht, (verify_iff hx _).mpr ?_⟩
      simpa only [cert, firstFrame_delimit, afterFrame_delimit, values_eq (bitDecode_bitEncode _)]
        using hc
    · rintro ⟨c, -, hc⟩
      exact sound ((verify_iff hx c).mp hc)

end MetaMathlibExt.Complexity.NPComplete.SingleMachineUnitChainsUnitLagWeightedCompletion
