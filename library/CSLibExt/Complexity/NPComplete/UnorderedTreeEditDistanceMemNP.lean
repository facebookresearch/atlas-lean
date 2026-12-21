/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.UnorderedTreeEditDistanceDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-!
# Unordered tree edit distance belongs to NP

The witness lists the intermediate parent and label tables. Each comes with a decreasing
rank for parent edges and a map for the next edit (for the last table, the final isomorphism).
We can delete both trees down to the empty forest and reverse the second path, so even a binary
budget never requires more edits than the two input sizes combined. Applying the same truncation
to labels throughout the path bounds their bit lengths without changing either endpoint.

* `Reads` and `Tests` compose polynomial-time operations on raw bitstrings with specifications
  on decoded values. `Reads.each` checks a predicate at every index, not just every distinct row.
* `Ranked` checks acyclicity by requiring ranks to decrease towards parents. The number of
  proper ancestors gives a bounded choice of ranks.
* `Link` checks an embedding, with optional exceptions for a deleted vertex or a relabeled one.
  Reversing the tables handles insertion. With neither exception the check verifies isomorphism.
* `sound` and `complete` relate `Check` to the edit sequence in the problem definition. `cost`
  bounds the certificate encoding, and `verifier` rejects undecodable inputs and witnesses.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnorderedTreeEditDistance

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyFromRaw polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Checking all indices of a table

Count frames with a binary counter. Stop before the first failing index. A successful run
returns the length, so the same loop also computes lengths by using the constant true test.
-/

private def carry (q b : Bool) : Bool × Bits := (q && b, [if q then !b else b])

private def inc : Bits → Bits := scan carry (fun q => if q then [true] else []) true

private theorem scan_clear (l : Bits) :
    scan carry (fun q => if q then [true] else []) false l = l := by
  induction l <;> simp_all [scan, carry]

private theorem len_inc (l : Bits) : (inc l).length ≤ l.length + 1 := by
  induction l with
  | nil => exact le_rfl
  | cons b l ih => cases b <;> simp [inc, scan, carry, scan_clear] at *; omega

private theorem inc_nat (n : ℕ) : inc (encodeNat n) = encodeNat (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n; rfl
    rw [TM2Recursive.encodeNat_eq_cons hn, TM2Recursive.encodeNat_eq_cons (by omega : n + 1 ≠ 0)]
    by_cases h : n % 2 = 1
    · simpa [inc, scan, carry, h, show (n + 1) % 2 ≠ 1 by omega,
        show (n + 1) / 2 = n / 2 + 1 by omega] using ih (n / 2) (by omega)
    · simp [inc, scan, carry, h, scan_clear, show (n + 1) % 2 = 1 by omega,
        show (n + 1) / 2 = n / 2 by omega]

private theorem rawId : IsPolyTime (fun s : Bits => s) := by
  simpa only [funext scan_clear] using
    (polyScan carry (fun q => if q then [true] else []) false)

private def pack (c b : Bits) := delimit c ++ b

private def tick (p : Bits → Bool) (s : Bits) : Bits :=
  let c := firstFrame s
  let j := firstFrame (afterFrame s)
  let xs := afterFrame (afterFrame s)
  if xs.isEmpty || !p (pack c j) then s else pack c (pack (inc j) (afterFrame xs))

private def run (p : Bits → Bool) (c xs : Bits) : Bits :=
  let s := pack c (pack [] xs)
  (tick p)^[(bitEncode s).length + 1] s

private theorem polyRun {p : Bits → Bool} (hp : IsPolyTime p) {xs : Bits → Bits}
    (hx : IsPolyTime xs) : IsPolyTime fun c => run p c (xs c) := by
  have hf := polyFirstFrame
  have hj := polyAfterFrame.comp hf
  have hr := polyAfterFrame.comp polyAfterFrame
  have ht : IsPolyTime (tick p) :=
    polyIte (combine Bool.or (hr.comp polyIsEmpty) (polyNotB ((polyPack hf hj).comp hp)))
      rawId (polyPack hf (polyPack (hj.comp (polyScan carry _ true)) (hr.comp polyAfterFrame)))
  refine (polyPack rawId (polyPack (polyConst []) hx)).comp (ht.iterate 12 ?_)
  intro s
  have := length_frames s
  have := length_frames (afterFrame s)
  have := length_afterFrame_le (afterFrame (afterFrame s))
  have := len_inc (firstFrame (afterFrame s))
  by_cases he : (afterFrame (afterFrame s)).isEmpty ||
      !p (pack (firstFrame s) (firstFrame (afterFrame s)))
  · simp only [length_bitEncode_bits, tick, ite_eq_left he]; omega
  · simp only [length_bitEncode_bits, tick, ite_eq_right he]
    simp only [pack, List.length_append, length_delimit]
    omega

private theorem tick_spec (p : Bits → Bool) (c : Bits) (k j : ℕ) (bs : List Bits)
    (hk : bs.length ≤ k) :
    let s := (tick p)^[k] (pack c (pack (encodeNat j) (bs.map delimit).flatten))
    ((afterFrame (afterFrame s)).isEmpty = true ↔
      ∀ i < bs.length, p (pack c (encodeNat (j + i))) = true) ∧
    ((afterFrame (afterFrame s)).isEmpty = true →
      firstFrame (afterFrame s) = encodeNat (j + bs.length)) := by
  induction k generalizing j bs with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (by omega : bs.length = 0)]
    simp [pack, -List.append_nil]
  | succ k ih =>
    cases bs with
    | nil =>
      have he : tick p (pack c (pack (encodeNat j) [])) = pack c (pack (encodeNat j) []) := by
        simp [tick, pack, -List.append_nil]
      simp only [List.map_nil, List.flatten_nil, Function.iterate_fixed he]
      simp [pack, -List.append_nil]
    | cons b bs =>
      have hn : (delimit b ++ (bs.map delimit).flatten).isEmpty = false := by
        cases b <;> rfl
      cases h : p (pack c (encodeNat j)) with
      | false =>
        have he : tick p (pack c (pack (encodeNat j) (delimit b ++ (bs.map delimit).flatten))) =
            pack c (pack (encodeNat j) (delimit b ++ (bs.map delimit).flatten)) := by
          simp [tick, pack] at h ⊢
          simp [h]
        simp only [List.map_cons, List.flatten_cons, Function.iterate_fixed he]
        simp only [pack, afterFrame_delimit, hn, Bool.false_eq_true, false_iff, false_implies,
          and_true]
        exact fun hh => Bool.false_ne_true (h.symm.trans (hh 0 (by simp)))
      | true =>
        have he : tick p (pack c (pack (encodeNat j) (delimit b ++ (bs.map delimit).flatten))) =
            pack c (pack (encodeNat (j + 1)) (bs.map delimit).flatten) := by
          unfold pack at h
          simp only [tick, pack, firstFrame_delimit, afterFrame_delimit, hn, h, inc_nat]
          rfl
        simp only [List.map_cons, List.flatten_cons, Function.iterate_succ_apply, he,
          List.length_cons]
        obtain ⟨h₁, h₂⟩ := ih (j + 1) bs (by simp at hk; omega)
        refine ⟨h₁.trans ?_, by simpa [Nat.add_assoc, Nat.add_comm 1] using h₂⟩
        constructor
        · intro a i hi
          cases i with
          | zero => exact h
          | succ i => simpa [Nat.add_assoc, Nat.add_comm 1] using a i (by omega)
        · intro a i hi
          simpa [Nat.add_assoc, Nat.add_comm 1] using a (i + 1) (by omega)

private theorem run_spec {β : Type} [BitstringEncoding β] {x : Bits} {l : List β}
    (hx : bitDecode x = some l) (p : Bits → Bool) (c : Bits) :
    let s := run p c x
    ((afterFrame (afterFrame s)).isEmpty = true ↔
      ∀ j < l.length, p (pack c (encodeNat j)) = true) ∧
    ((afterFrame (afterFrame s)).isEmpty = true → firstFrame (afterFrame s) =
      encodeNat l.length) := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some l at hx
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  have hl := (List.mapM_eq_some_iff_forall₂.mp hm).length_eq
  have he := blocks_decode_sound hb
  have hk : bs.length ≤ (bitEncode (pack c (pack [] x))).length + 1 := by
    have := blocks_length_le hb
    simp only [length_bitEncode_bits, pack, List.length_append, length_delimit]
    omega
  have hs := tick_spec p c _ 0 bs hk
  simpa only [run, ← he, hl, zero_add, TM2Recursive.encodeNat_zero] using hs

/-! ### Polynomial-time tests on decoded tables -/

section
variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

-- These specifications also cover successful but noncanonical decodings.
private def Reads (f : α → β) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ s a, bitDecode s = some a → bitDecode (g s) = some (f a)

private def Tests (p : α → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ s a, bitDecode s = some a → (g s = true ↔ p a)

private theorem pair_read {s t : Bits} {a : α} {b : β}
    (h : bitDecode s = some a) (k : bitDecode t = some b) :
    bitDecode (pack s t) = some (a, b) := by
  change (match undelimit (delimit s ++ t) with
    | none => none
    | some (u, v) => match bitDecode u, bitDecode v with
      | some x, some y => some (x, y)
      | _, _ => none) = some (a, b)
  simp [h, k]

private theorem Reads.var : Reads (fun a : α => a) := ⟨_, rawId, fun _ _ h => h⟩

private theorem Reads.const (b : β) : Reads (fun _ : α => b) :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode _⟩

private theorem Reads.fst {f : α → β × γ} (h : Reads f) : Reads (fun a => (f a).1) := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun s a ha => (decode_pair_fields (he s a ha)).1⟩

private theorem Reads.snd {f : α → β × γ} (h : Reads f) : Reads (fun a => (f a).2) := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun s a ha => (decode_pair_fields (he s a ha)).2⟩

private theorem Reads.up {f : α → β} (h : Reads f) : Reads (fun a : α × ℕ => f a.1) := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, polyFirstFrame.comp hg, fun _ _ ha => he _ _ (decode_pair_fields ha).1⟩

private theorem Reads.succ {f : α → ℕ} (h : Reads f) : Reads (fun a => f a + 1) := by
  obtain ⟨g, hg, he⟩ := h
  refine ⟨_, (hg.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat).comp
    (show IsPolyTime inc from polyScan _ _ _), fun s a ha => ?_⟩
  have hd : decodeNat (g s) = f a := Option.some.inj (he s a ha)
  simp only [Function.comp_apply, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, hd,
    inc_nat]
  exact bitDecode_bitEncode _

private theorem Reads.get {f : α → List β} {i : α → ℕ} (hf : Reads f) (hi : Reads i) (d : β) :
    Reads (fun a => (f a).getD (i a) d) := by
  obtain ⟨g, hg, eg⟩ := hf
  obtain ⟨j, hj, ej⟩ := hi
  refine ⟨_, polyIte (polyFrameLt hj hg) (polyFrameAt hj hg) (polyConst (bitEncode d)),
    fun s a ha => ?_⟩
  have hd : decodeNat (j s) = i a := Option.some.inj (ej s a ha)
  simp only [frameLt_decode (eg s a ha), ← hd]
  by_cases ht : decodeNat (j s) < (f a).length
  · simpa [ht, List.getD_eq_getElem?_getD] using frameAt_decode (eg s a ha) ht
  · simp [ht, List.getD_eq_getElem?_getD]

private theorem Reads.len {f : α → List β} (hf : Reads f) : Reads (fun a => (f a).length) := by
  obtain ⟨g, hg, eg⟩ := hf
  have ht : IsPolyTime (fun _ : Bits => true) := polyHead (polyConst [true])
  refine ⟨_, ((polyRun ht hg).comp polyAfterFrame).comp polyFirstFrame, fun s a ha => ?_⟩
  obtain ⟨h, he⟩ := run_spec (eg s a ha) (fun _ => true) s
  simp only [Function.comp_apply, he (h.mpr (by simp))]
  exact bitDecode_bitEncode _

variable {p q : α → Prop} {i j : α → ℕ}

private theorem Tests.and (hp : Tests p) (hq : Tests q) : Tests fun a => p a ∧ q a := by
  obtain ⟨f, hf, ef⟩ := hp
  obtain ⟨g, hg, eg⟩ := hq
  exact ⟨_, combine Bool.and hf hg, fun s a h => by simp [ef s a h, eg s a h]⟩

private theorem Tests.or (hp : Tests p) (hq : Tests q) : Tests fun a => p a ∨ q a := by
  obtain ⟨f, hf, ef⟩ := hp
  obtain ⟨g, hg, eg⟩ := hq
  exact ⟨_, combine Bool.or hf hg, fun s a h => by simp [ef s a h, eg s a h]⟩

private theorem Tests.neg (hp : Tests p) : Tests fun a => ¬p a := by
  obtain ⟨f, hf, ef⟩ := hp
  exact ⟨_, polyNotB hf, fun s a h => by simp [← ef s a h]⟩

private theorem Tests.imp (hp : Tests p) (hq : Tests q) : Tests fun a => p a → q a := by
  simpa only [Classical.not_not, not_and, Classical.not_imp] using (hp.and hq.neg).neg

private theorem Reads.eq (hi : Reads i) (hj : Reads j) : Tests fun a => i a = j a := by
  obtain ⟨f, hf, ef⟩ := hi
  obtain ⟨g, hg, eg⟩ := hj
  refine ⟨_, polyNatEq hf hg, fun s a h => ?_⟩
  rw [decide_eq_true_eq, show decodeNat (f s) = i a from Option.some.inj (ef s a h),
    show decodeNat (g s) = j a from Option.some.inj (eg s a h)]

private theorem Reads.lt (hi : Reads i) (hj : Reads j) : Tests fun a => i a < j a := by
  obtain ⟨f, hf, ef⟩ := hi
  obtain ⟨g, hg, eg⟩ := hj
  refine ⟨_, polyNatLt hf hg, fun s a h => ?_⟩
  rw [decide_eq_true_eq, show decodeNat (f s) = i a from Option.some.inj (ef s a h),
    show decodeNat (g s) = j a from Option.some.inj (eg s a h)]

private theorem Reads.le (hi : Reads i) (hj : Reads j) : Tests fun a => i a ≤ j a := by
  simpa only [not_lt] using (hj.lt hi).neg

private theorem Reads.each {f : α → List β} (hf : Reads f) {r : α → ℕ → Prop}
    (hr : Tests fun z : α × ℕ => r z.1 z.2) : Tests fun a => ∀ j < (f a).length, r a j := by
  obtain ⟨g, hg, eg⟩ := hf
  obtain ⟨p, hp, ep⟩ := hr
  refine ⟨_, ((polyRun hp hg).comp polyAfterFrame).comp (polyAfterFrame.comp polyIsEmpty),
    fun s a h => ?_⟩
  simp only [Function.comp_apply, (run_spec (eg s a h) p s).1]
  exact forall_congr' fun j => forall_congr' fun _ =>
    ep _ (a, j) (pair_read h (bitDecode_bitEncode _))

private theorem Reads.someIdx {f : α → List β} (hf : Reads f) {r : α → ℕ → Prop}
    (hr : Tests fun z : α × ℕ => r z.1 z.2) : Tests fun a => ∃ j < (f a).length, r a j := by
  simpa only [not_forall, Classical.not_not, exists_prop] using
    (hf.each (r := fun a j => ¬r a j) hr.neg).neg

end

private theorem Tests.branch {α : Type} [BitstringEncoding α] {p : α → Prop}
    [∀ a, Decidable (p a)] {f g : α → ℕ} (hp : Tests p) (hf : Reads f) (hg : Reads g) :
    Reads fun a => if p a then f a else g a := by
  obtain ⟨u, hu, eu⟩ := hp
  obtain ⟨v, hv, ev⟩ := hf
  obtain ⟨w, hw, ew⟩ := hg
  refine ⟨_, polyIte hu hv hw, fun s a h => ?_⟩
  by_cases ha : p a <;> simp [eu s a h, ha, ev s a h, ew s a h]

/-! ### Forest tables and certificates of acyclicity -/

private abbrev Table := List (ℕ × ℕ)
private abbrev Vec := List ℕ

private def pc {n : ℕ} : Option (Fin n) → ℕ
  | none => 0
  | some x => x.val + 1

private theorem pc_inj {n : ℕ} : Function.Injective (pc (n := n)) := by
  intro x y h
  cases x <;> cases y <;> simp_all [pc, Fin.ext_iff]

private theorem pc_le {n : ℕ} (x : Option (Fin n)) : pc x ≤ n := by
  cases x with
  | none => exact Nat.zero_le _
  | some a => exact a.isLt

private def table (F : LabeledForest) : Table :=
  List.ofFn fun j => (pc (F.parent j), F.label j)

private def Valid (t : Table) := ∀ p ∈ t, p.1 ≤ t.length

private theorem valid_table (F : LabeledForest) : Valid (table F) := by
  simp only [Valid, table, List.mem_ofFn, List.length_ofFn]
  rintro _ ⟨j, rfl⟩
  exact pc_le _

private theorem row (t : Table) (ht : Valid t) (x : Fin t.length) :
    t.getD x.val (0, 0) = (pc ((ofList t).parent x), (ofList t).label x) := by
  have h := ht _ (List.getElem_mem x.isLt)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem x.isLt, Option.getD_some,
    ofList]
  refine Prod.ext ?_ rfl
  cases he : t[x.val].1 with
  | zero => rfl
  | succ k =>
    rw [he] at h
    simp [show k < t.length by omega, pc]

private theorem labeled_ext {F G : LabeledForest} (hn : F.n = G.n)
    (h : ∀ x : Fin F.n, (pc (F.parent x), F.label x) =
      (pc (G.parent (x.cast hn)), G.label (x.cast hn))) : F = G := by
  rcases F with ⟨n, p, a⟩
  rcases G with ⟨m, q, b⟩
  change n = m at hn
  subst m
  have hp : p = q := funext fun x => pc_inj (Prod.mk.inj (h x)).1
  have ha : a = b := funext fun x => (Prod.mk.inj (h x)).2
  rw [hp, ha]

private theorem read_table (F : LabeledForest) : ofList (table F) = F := by
  have hn : (table F).length = F.n := List.length_ofFn
  apply labeled_ext hn
  intro x
  rw [← row _ (valid_table F) x]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem x.isLt, Option.getD_some]
  simp [table, Fin.cast]

private def Decreasing (F : LabeledForest) (r : Fin F.n → ℕ) :=
  ∀ x y, F.parent x = some y → r y < r x

private theorem acyclic_of_decreasing {F : LabeledForest} {r : Fin F.n → ℕ}
    (h : Decreasing F r) : F.Acyclic := by
  have aux (x y) (hxy : Relation.TransGen (fun a b => F.parent a = some b) x y) : r y < r x := by
    induction hxy with
    | single hxy => exact h _ _ hxy
    | tail _ hyz ih => exact lt_trans (h _ _ hyz) ih
  exact fun x hx => lt_irrefl _ (aux x x hx)

private theorem rank_exists {F : LabeledForest} (ha : F.Acyclic) :
    ∃ r : Fin F.n → ℕ, Decreasing F r ∧ ∀ x, r x ≤ F.n := by
  classical
  let s (x : Fin F.n) := Finset.univ.filter (fun y =>
    Relation.TransGen (fun a b => F.parent a = some b) x y)
  have hs (x y) : y ∈ s x ↔ Relation.TransGen (fun a b => F.parent a = some b) x y := by
    simp [s]
  refine ⟨fun x => (s x).card, ?_, fun x => by simpa using (s x).card_le_univ⟩
  intro x y h
  apply Finset.card_lt_card
  refine ⟨fun z hz => (hs x z).mpr (.head h ((hs y z).mp hz)), fun hsub => ha y ?_⟩
  exact (hs y y).mp (hsub ((hs x y).mpr (.single h)))

private def Ranked (t : Table) (r : Vec) : Prop :=
  (∀ x < t.length, (t.getD x (0, 0)).1 ≤ t.length) ∧
    ∀ x < t.length, ∀ y < t.length,
      (t.getD x (0, 0)).1 = y + 1 → r.getD y 0 < r.getD x 0

private def Rooted (t : Table) : Prop :=
  ∃ x < t.length, (t.getD x (0, 0)).1 = 0 ∧
    ∀ y < t.length, (t.getD y (0, 0)).1 = 0 → y = x

private theorem ranked_iff (t : Table) (r : Vec) :
    Ranked t r ↔ Valid t ∧ Decreasing (ofList t) (fun x => r.getD x.val 0) := by
  have hv : (∀ x < t.length, (t.getD x (0, 0)).1 ≤ t.length) ↔ Valid t := by
    constructor
    · intro h p hp
      obtain ⟨x, hx, rfl⟩ := List.mem_iff_getElem.mp hp
      simpa [List.getD_eq_getElem?_getD, hx] using h x hx
    · intro h x hx
      simpa [List.getD_eq_getElem?_getD, hx] using h _ (List.getElem_mem hx)
  unfold Ranked
  rw [hv]
  refine and_congr_right fun ht => ⟨?_, ?_⟩
  · intro h x y e
    apply h x.val x.isLt y.val y.isLt
    rw [row t ht x, e]; rfl
  · intro h x hx y hy e
    rw [row t ht ⟨x, hx⟩] at e
    exact h ⟨x, hx⟩ ⟨y, hy⟩ (pc_inj e)

private theorem rooted_iff {t : Table} (ht : Valid t) :
    Rooted t ↔ ∃! x, (ofList t).parent x = none := by
  have hr (x : Fin t.length) : (t.getD x.val (0, 0)).1 = 0 ↔ (ofList t).parent x = none := by
    rw [row t ht x]
    change pc ((ofList t).parent x) = pc (n := t.length) none ↔ _
    exact pc_inj.eq_iff
  constructor
  · rintro ⟨x, hx, h, hu⟩
    refine ⟨⟨x, hx⟩, (hr ⟨x, hx⟩).mp h, fun y hy => ?_⟩
    exact Fin.ext (hu _ y.isLt ((hr y).mpr hy))
  · rintro ⟨x, hx, hu⟩
    exact ⟨x.val, x.isLt, (hr x).mpr hx,
      fun y hy h => congrArg Fin.val (hu ⟨y, hy⟩ ((hr ⟨y, hy⟩).mp h))⟩

private def Short (n : ℕ) (v : Vec) : Prop := v.length ≤ n + 1 ∧ ∀ a ∈ v, a ≤ n

private theorem ranks {t : Table} (ht : Valid t) (ha : (ofList t).Acyclic) :
    ∃ v, Ranked t v ∧ Short t.length v := by
  obtain ⟨r, hr, hb⟩ := rank_exists ha
  refine ⟨List.ofFn r, (ranked_iff _ _).mpr ⟨ht, ?_⟩, ?_⟩
  · have e : (fun x : Fin (ofList t).n => (List.ofFn r).getD x.val 0) = r := by
      funext x
      simp [List.getD_eq_getElem?_getD, x.isLt]
    rwa [e]
  · simp only [Short, List.length_ofFn, List.mem_ofFn]
    exact ⟨Nat.le_succ _, fun _ ⟨x, hx⟩ => hx ▸ hb x⟩

/-! ### Local checks for a single edit

The embedding goes from the smaller table `u` to `t`. Codes `d` and `v` indicate the
omitted vertex of `t` and the exceptional label of `u`, respectively; zero means no exception.
`b` is the parent code to substitute for `d`. The first cell of `m` is padding, so a nonzero
parent code indexes the image table directly.
-/

private def image (m : Vec) (x : ℕ) := m.getD (x + 1) 0

private def liftCode (m : Vec) (a : ℕ) := if a = 0 then 0 else m.getD a 0 + 1

private def Link (t u : Table) (m : Vec) (d b v : ℕ) : Prop :=
  (∀ x < u.length, image m x < t.length) ∧
  (∀ x < u.length, ∀ y < u.length, image m x = image m y → x = y) ∧
  (∀ x < u.length, image m x + 1 ≠ d) ∧
  (∀ y < t.length, y + 1 ≠ d → ∃ x < u.length, image m x = y) ∧
  (∀ x < u.length, x + 1 ≠ v → (u.getD x (0, 0)).2 = (t.getD (image m x) (0, 0)).2) ∧
  ∀ x < u.length, liftCode m (u.getD x (0, 0)).1 =
    if (t.getD (image m x) (0, 0)).1 = d then b else (t.getD (image m x) (0, 0)).1

private abbrev parentOf (t : Table) (x : Fin t.length) : Option (Fin t.length) :=
  (ofList t).parent x

private def Matches (t u : Table) (d : Option (Fin t.length)) (v : Option (Fin u.length))
    (e : Fin u.length → Fin t.length) : Prop :=
  Function.Injective e ∧ (∀ x, some (e x) ≠ d) ∧
    (∀ y, some y ≠ d → ∃ x, e x = y) ∧
    (∀ x, some x ≠ v → (ofList u).label x = (ofList t).label (e x)) ∧
    ∀ x, ((ofList u).parent x).map e = if parentOf t (e x) = d then
      d.bind (ofList t).parent else (ofList t).parent (e x)

private theorem code_eq {n : ℕ} (x y : Option (Fin n)) : pc x = pc y ↔ x = y := pc_inj.eq_iff

private theorem jump_iff {n : ℕ} (a p d q : Option (Fin n)) :
    pc a = (if pc p = pc d then pc q else pc p) ↔ a = (if p = d then q else p) := by
  by_cases h : p = d <;> simp [code_eq, h]

private theorem link_iff {t u : Table} (ht : Valid t) (hu : Valid u) (m : Vec)
    (d : Option (Fin t.length)) (v : Option (Fin u.length)) :
    Link t u m (pc d) (pc (d.bind (ofList t).parent)) (pc v) ↔
      ∃ e : Fin u.length → Fin t.length, (∀ x, image m x.val = (e x).val) ∧
        Matches t u d v e := by
  have aux (e : Fin u.length → Fin t.length) (he : ∀ x, image m x.val = (e x).val)
      (x : Fin u.length) :
      liftCode m (u.getD x.val (0, 0)).1 = pc (((ofList u).parent x).map e) := by
    rw [row u hu x]
    dsimp only
    cases (ofList u).parent x with
    | none => rfl
    | some y => exact congrArg Nat.succ (he y)
  have ne {n : ℕ} (x : Fin n) (a : Option (Fin n)) : x.val + 1 ≠ pc a ↔ some x ≠ a :=
    not_congr (show pc (some x) = pc a ↔ some x = a from pc_inj.eq_iff)
  constructor
  · rintro ⟨hb, hi, hn, hs, hl, hp⟩
    let e : Fin u.length → Fin t.length := fun x => ⟨image m x.val, hb x.val x.isLt⟩
    refine ⟨e, fun _ => rfl, fun x y h => Fin.ext (hi _ x.isLt _ y.isLt (congrArg Fin.val h)),
      fun x => (ne (e x) d).mp (hn _ x.isLt), ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨x, hx, h⟩ := hs _ y.isLt ((ne y d).mpr hy)
      exact ⟨⟨x, hx⟩, Fin.ext h⟩
    · intro x hx
      have h := hl _ x.isLt ((ne x v).mpr hx)
      rw [row u hu x, show image m x.val = (e x).val from rfl, row t ht (e x)] at h
      exact h
    · intro x
      have h := hp _ x.isLt
      rw [aux e (fun _ => rfl) x, show image m x.val = (e x).val from rfl, row t ht (e x)] at h
      exact (jump_iff _ (parentOf t (e x)) d _).mp h
  · rintro ⟨e, he, hi, hn, hs, hl, hp⟩
    refine ⟨fun x hx => (he ⟨x, hx⟩).symm ▸ (e ⟨x, hx⟩).isLt, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy h
      exact congrArg Fin.val (hi (Fin.ext ((he ⟨x, hx⟩).symm.trans (h.trans (he ⟨y, hy⟩)))))
    · intro x hx
      exact (he ⟨x, hx⟩).symm ▸ (ne _ d).mpr (hn ⟨x, hx⟩)
    · intro y hy h
      obtain ⟨x, hx⟩ := hs ⟨y, hy⟩ ((ne ⟨y, hy⟩ d).mp h)
      exact ⟨x.val, x.isLt, (he x).trans (congrArg Fin.val hx)⟩
    · intro x hx h
      let z : Fin u.length := ⟨x, hx⟩
      change (u.getD z.val _).2 = (t.getD (image m z.val) _).2
      rw [row u hu z, he z, row t ht (e z)]
      exact hl z ((ne z v).mp h)
    · intro x hx
      let z : Fin u.length := ⟨x, hx⟩
      change liftCode m (u.getD z.val (0, 0)).1 = if (t.getD (image m z.val) (0, 0)).1 = _
        then _ else (t.getD (image m z.val) (0, 0)).1
      rw [aux e he z, he z, row t ht (e z)]
      exact (jump_iff _ (parentOf t (e z)) d _).mpr (hp z)

private def MapOk (t u : Table) (m : Vec) (v : ℕ) := Link t u m 0 0 v

private def DelOk (t u : Table) (m : Vec) (x : ℕ) :=
  x < t.length ∧ Link t u m (x + 1) (t.getD x (0, 0)).1 0

private def StepOk (t u : Table) (m : Vec) (x : ℕ) :=
  (x < u.length ∧ MapOk t u m (x + 1)) ∨ DelOk t u m x ∨ DelOk u t m x

private theorem map_iff {t u : Table} (ht : Valid t) (hu : Valid u) (m : Vec)
    (v : Option (Fin u.length)) : MapOk t u m (pc v) ↔
    ∃ e : Fin u.length ≃ Fin t.length, (∀ x, image m x.val = (e x).val) ∧
      (∀ x, ((ofList u).parent x).map e = (ofList t).parent (e x)) ∧
      ∀ x, some x ≠ v → (ofList u).label x = (ofList t).label (e x) := by
  have hh (p : Option (Fin t.length)) : (if p = none then none else p) = p := by cases p <;> rfl
  unfold MapOk
  rw [show Link t u m 0 0 (pc v) ↔ _ from link_iff ht hu m none v]
  constructor
  · rintro ⟨e, he, hi, _, hs, hl, hp⟩
    exact ⟨Equiv.ofBijective e ⟨hi, fun y => hs y (by simp)⟩, he,
      fun x => (hp x).trans (hh (parentOf t (e x))), hl⟩
  · rintro ⟨e, he, hp, hl⟩
    exact ⟨e, he, e.injective, fun _ => by simp, fun y _ => e.surjective y, hl,
      fun x => (hp x).trans (hh (parentOf t (e x))).symm⟩

private theorem del_iff {t u : Table} (ht : Valid t) (hu : Valid u) (m : Vec) (v : Fin t.length) :
    DelOk t u m v.val ↔ ∃ e : Fin u.length → Fin t.length, (∀ x, image m x.val = (e x).val) ∧
      Function.Injective e ∧ (∀ x, e x ≠ v) ∧ (∀ y, y ≠ v → ∃ x, e x = y) ∧
      (∀ x, (ofList u).label x = (ofList t).label (e x)) ∧
      ∀ x, ((ofList u).parent x).map e =
        if parentOf t (e x) = some v then (ofList t).parent v else (ofList t).parent (e x) := by
  unfold DelOk
  rw [row t ht v, and_iff_right v.isLt]
  simpa only [Matches, Option.some.injEq, reduceCtorEq, not_false_eq_true, forall_const,
    Option.bind_some, pc, ofList, ne_eq, parentOf] using link_iff ht hu m (some v) none

private theorem step_sound {t u : Table} (ht : Valid t) (hu : Valid u) {m : Vec} {x : ℕ}
    (h : StepOk t u m x) : EditStep (ofList t) (ofList u) := by
  rcases h with ⟨hx, h⟩ | h | h
  · obtain ⟨e, _, hp, hl⟩ := (map_iff ht hu m (some ⟨x, hx⟩)).mp h
    exact .inl ⟨e, ⟨x, hx⟩, hp, fun y hy => hl y (mt Option.some.inj hy)⟩
  · obtain ⟨e, _, he⟩ := (del_iff ht hu m ⟨x, h.1⟩).mp h
    exact .inr (.inl ⟨⟨x, h.1⟩, e, he⟩)
  · obtain ⟨e, _, he⟩ := (del_iff hu ht m ⟨x, h.1⟩).mp h
    exact .inr (.inr ⟨⟨x, h.1⟩, e, he⟩)

private theorem write_map {a b n : ℕ} (ha : a ≤ n) (hb : b ≤ n) (e : Fin a → Fin b) :
    ∃ m, Short n m ∧ ∀ x, image m x.val = (e x).val := by
  refine ⟨0 :: List.ofFn (fun x => (e x).val), ?_, ?_⟩
  · simp only [Short, List.length_cons, List.length_ofFn, List.mem_cons, List.mem_ofFn]
    refine ⟨by omega, ?_⟩
    rintro _ (rfl | ⟨x, rfl⟩)
    · exact Nat.zero_le _
    · exact (e x).isLt.le.trans hb
  · intro x
    simp [image, List.getD_eq_getElem?_getD, x.isLt]

private theorem del_complete {t u : Table} (ht : Valid t) (hu : Valid u) {n : ℕ}
    (ha : t.length ≤ n) (hb : u.length ≤ n) (h : Deletes (ofList t) (ofList u)) :
    ∃ m x, Short n m ∧ x ≤ n ∧ DelOk t u m x := by
  obtain ⟨v, e, he⟩ := h
  obtain ⟨m, hm, hm'⟩ := write_map hb ha e
  exact ⟨m, v.val, hm, v.isLt.le.trans ha, (del_iff ht hu m v).mpr ⟨e, hm', he⟩⟩

private theorem step_complete {t u : Table} (ht : Valid t) (hu : Valid u) {n : ℕ}
    (ha : t.length ≤ n) (hb : u.length ≤ n) (h : EditStep (ofList t) (ofList u)) :
    ∃ m x, Short n m ∧ x ≤ n ∧ StepOk t u m x := by
  rcases h with ⟨e, v, hp, hl⟩ | h | h
  · obtain ⟨m, hm, hm'⟩ := write_map hb ha e
    exact ⟨m, v.val, hm, v.isLt.le.trans hb, .inl ⟨v.isLt,
      (map_iff ht hu m (some v)).mpr ⟨e, hm', hp, fun x hx => hl x (mt (congrArg some) hx)⟩⟩⟩
  · obtain ⟨m, x, hm, hx, hd⟩ := del_complete ht hu ha hb h
    exact ⟨m, x, hm, hx, .inr (.inl hd)⟩
  · obtain ⟨m, x, hm, hx, hd⟩ := del_complete hu ht hb ha h
    exact ⟨m, x, hm, hx, .inr (.inr hd)⟩

/-! ### A uniform bound on the number of edits -/

private theorem remove_one (F : LabeledForest) (ha : F.Acyclic) (hn : F.n ≠ 0) :
    ∃ G : LabeledForest, G.n + 1 = F.n ∧ G.Acyclic ∧ Deletes F G := by
  obtain ⟨r, hr, _⟩ := rank_exists ha
  rcases F with ⟨_ | n, f, l⟩
  · exact (hn rfl).elim
  let v := Fin.last n
  let p (x : Fin n) := if f x.castSucc = some v then f v else f x.castSucc
  have aux (x : Fin n) (a : Fin (n + 1)) (h : p x = some a) : r a < r x.castSucc := by
    unfold p at h
    split at h
    · rename_i hv
      exact lt_trans (hr v a h) (hr x.castSucc v hv)
    · exact hr x.castSucc a h
  have ex (x : Fin n) : ∃ y : Option (Fin n), y.map Fin.castSucc = p x := by
    cases he : p x with
    | none => exact ⟨none, rfl⟩
    | some a =>
      have hne : a ≠ v := by
        rintro rfl
        unfold p at he
        split at he
        · exact lt_irrefl _ (hr _ _ he)
        · contradiction
      obtain ⟨y, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
      exact ⟨some y, rfl⟩
  choose q hq using ex
  refine ⟨⟨n, q, fun x => l x.castSucc⟩, rfl, ?_, v, Fin.castSucc, Fin.castSucc_injective _,
    fun x => Fin.castSucc_ne_last x, fun _ hy => Fin.exists_castSucc_eq.mpr hy, fun _ => rfl, hq⟩
  apply acyclic_of_decreasing (r := fun x => r x.castSucc)
  intro x y h
  exact aux x y.castSucc ((hq x).symm.trans (congrArg (Option.map Fin.castSucc) h))

private def Path (F G : LabeledForest) (k : ℕ) : Prop :=
  ∃ P : Fin (k + 1) → LabeledForest, P 0 = F ∧ P (Fin.last k) = G ∧ (∀ j, (P j).Acyclic) ∧
    ∀ j : Fin k, EditStep (P j.castSucc) (P j.succ)

private theorem through_empty (F G : LabeledForest) (hf : F.Acyclic) (hg : G.Acyclic) :
    Path F G (F.n + G.n) := by
  generalize he : F.n + G.n = k
  induction k generalizing F G with
  | zero =>
    have hn : F.n = 0 := by omega
    have hfg : F = G := by
      apply labeled_ext (by omega)
      intro x
      exact (Nat.not_lt_zero _ (hn ▸ x.isLt : x.val < 0)).elim
    exact ⟨fun _ => F, rfl, hfg, fun _ => hf, fun j => Fin.elim0 j⟩
  | succ k ih =>
    by_cases h : F.n = 0
    · obtain ⟨H, hn, ha, hd⟩ := remove_one G hg (by omega)
      obtain ⟨P, h₀, h₁, hA, hS⟩ := ih F H hf ha (by omega)
      refine ⟨Fin.lastCases G P, ?_, by simp, ?_, ?_⟩
      · change Fin.lastCases G P (0 : Fin (k + 1)).castSucc = F
        rw [Fin.lastCases_castSucc, h₀]
      · intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simpa using hg
        · simpa using hA i
      · intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simpa [h₁] using (show EditStep H G from .inr (.inr hd))
        · simpa only [Fin.succ_castSucc, Fin.lastCases_castSucc] using hS i
    · obtain ⟨H, hn, ha, hd⟩ := remove_one F hf h
      obtain ⟨P, h₀, h₁, hA, hS⟩ := ih H G ha hg (by omega)
      refine ⟨Fin.cases F P, by simp, ?_, ?_, ?_⟩
      · change Fin.cases F P (Fin.last k).succ = G
        rw [Fin.cases_succ, h₁]
      · intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · simpa using hf
        · simpa using hA i
      · intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · change EditStep F (Fin.cases F P (0 : Fin (k + 1)).succ)
          rw [Fin.cases_succ, h₀]
          exact .inr (.inl hd)
        · simpa [← Fin.succ_castSucc] using hS i

private theorem growth {F G : LabeledForest} (h : EditStep F G) : G.n ≤ F.n + 1 := by
  rcases h with ⟨e, _⟩ | ⟨_, e, hi, _⟩ | ⟨v, e, _, _, hs, _⟩
  · simpa using (Fintype.card_le_of_injective e e.injective).trans
      (Nat.le_succ (Fintype.card (Fin F.n)))
  · simpa using (Fintype.card_le_of_injective e hi).trans (Nat.le_succ (Fintype.card (Fin F.n)))
  · have hsur : Function.Surjective (fun z : Option (Fin F.n) => (z.map e).getD v) := by
      intro y
      by_cases hy : y = v
      · exact ⟨none, hy.symm⟩
      obtain ⟨x, rfl⟩ := hs y hy
      exact ⟨some x, rfl⟩
    simpa using Fintype.card_le_of_surjective _ hsur

private def paint (f : ℕ → ℕ) (F : LabeledForest) : LabeledForest :=
  { F with label := f ∘ F.label }

private theorem paint_step (f : ℕ → ℕ) {F G : LabeledForest} (h : EditStep F G) :
    EditStep (paint f F) (paint f G) := by
  have hd {A B} : Deletes A B → Deletes (paint f A) (paint f B) := by
    rintro ⟨v, e, hi, hn, hs, hl, hp⟩
    exact ⟨v, e, hi, hn, hs, fun x => congrArg f (hl x), hp⟩
  rcases h with ⟨e, x, hp, hl⟩ | h | h
  · exact .inl ⟨e, x, hp, fun y hy => congrArg f (hl y hy)⟩
  · exact .inr (.inl (hd h))
  · exact .inr (.inr (hd h))

private theorem short_path {i : UnorderedTreeEditDistanceInstance} (hw : WellFormed i)
    (hf : UnorderedTreeEditDistanceFeasible i) :
    ∃ k ≤ i.2.2, k ≤ i.1.length + i.2.1.length ∧ ∃ P : Fin (k + 1) → LabeledForest,
      P 0 = ofList i.1 ∧ Iso (P (Fin.last k)) (ofList i.2.1) ∧ (∀ j, (P j).Acyclic) ∧
      ∀ j : Fin k, EditStep (P j.castSucc) (P j.succ) := by
  by_cases h : i.1.length + i.2.1.length ≤ i.2.2
  · obtain ⟨P, h₀, h₁, hA, hS⟩ := through_empty _ _ hw.2.2.1.1 hw.2.2.2.1
    refine ⟨_, h, le_rfl, P, h₀, ?_, hA, hS⟩
    rw [show P (Fin.last (i.1.length + i.2.1.length)) = ofList i.2.1 from h₁]
    exact ⟨Equiv.refl _, fun x => by simp, fun _ => rfl⟩
  obtain ⟨k, hk, hp⟩ := hf
  exact ⟨k, hk, by omega, hp⟩

/-! ### Checking the whole path -/

-- Each entry consists of the forest, its ranks, the map and the exceptional node index.
private abbrev Entry := Table × Vec × Vec × ℕ
-- Number of edits, ranks for the target, then one entry per state (including endpoints).
private abbrev Cert := ℕ × Vec × List Entry
private abbrev Inst := UnorderedTreeEditDistanceInstance

private def entry (l : List Entry) (j : ℕ) : Entry := l.getD j ([], [], [], 0)

private def Check (i : Inst) (c : Cert) : Prop :=
  c.1 ≤ i.2.2 ∧ c.2.2.length = c.1 + 1 ∧
  (entry c.2.2 0).1 = i.1 ∧ Rooted i.1 ∧ Rooted i.2.1 ∧ Ranked i.2.1 c.2.1 ∧
  (∀ j < c.2.2.length, Ranked (entry c.2.2 j).1 (entry c.2.2 j).2.1) ∧
  (∀ j < c.2.2.length, j < c.1 → StepOk (entry c.2.2 j).1 (entry c.2.2 (j + 1)).1
    (entry c.2.2 j).2.2.1 (entry c.2.2 j).2.2.2) ∧
  MapOk (entry c.2.2 c.1).1 i.2.1 (entry c.2.2 c.1).2.2.1 0

private theorem ranked_sound {t : Table} {r : Vec} (h : Ranked t r) :
    Valid t ∧ (ofList t).Acyclic :=
  ⟨((ranked_iff _ _).mp h).1, acyclic_of_decreasing ((ranked_iff _ _).mp h).2⟩

private theorem sound {i : Inst} {c : Cert} (h : Check i c) :
    WellFormed i ∧ UnorderedTreeEditDistanceFeasible i := by
  rcases c with ⟨k, r, l⟩
  simp only [Check] at h
  obtain ⟨hk, hlen, h₀, h₁, h₂, hr, hA, hS, he⟩ := h
  have hv (j : Fin (k + 1)) := ranked_sound (hA j.val (by omega))
  have hstart := ranked_sound (hA 0 (by omega))
  rw [h₀] at hstart
  obtain ⟨ht, ha⟩ := ranked_sound hr
  refine ⟨⟨hstart.1, ht, ⟨hstart.2, (rooted_iff hstart.1).mp h₁⟩, ha, (rooted_iff ht).mp h₂⟩,
    k, hk, fun j => ofList (entry l j.val).1, congrArg ofList h₀, ?_, fun j => (hv j).2, ?_⟩
  · obtain ⟨e, _, hp, hl⟩ := (map_iff (hv (Fin.last k)).1 ht _ none).mp he
    exact ⟨e, hp, fun x => hl x (by simp)⟩
  · intro j
    exact step_sound (hv j.castSucc).1 (hv j.succ).1 (hS j.val (by omega) j.isLt)

private def SmallTable (n : ℕ) (t : Table) :=
  t.length ≤ n ∧ ∀ a ∈ t, a.1 ≤ n ∧ a.2.size ≤ n

private def SmallEntry (n : ℕ) (z : Entry) :=
  SmallTable n z.1 ∧ Short n z.2.1 ∧ Short n z.2.2.1 ∧ z.2.2.2 ≤ n

private def Small (n : ℕ) (c : Cert) :=
  c.1 ≤ n ∧ Short n c.2.1 ∧ c.2.2.length ≤ n + 1 ∧ ∀ z ∈ c.2.2, SmallEntry n z

private theorem short_mono {n m : ℕ} {v : Vec} (h : Short n v) (hn : n ≤ m) : Short m v :=
  ⟨h.1.trans (Nat.succ_le_succ hn), fun a ha => (h.2 a ha).trans hn⟩

private theorem write_path {i : Inst} (hw : WellFormed i) {k n : ℕ} (hk : k ≤ i.2.2)
    (hkn : k ≤ n) (ht : i.2.1.length ≤ n) (T : Fin (k + 1) → Table) (h₀ : T 0 = i.1)
    (hIso : Iso (ofList (T (Fin.last k))) (ofList i.2.1))
    (hA : ∀ j, Valid (T j) ∧ (ofList (T j)).Acyclic ∧ SmallTable n (T j))
    (hS : ∀ j : Fin k, EditStep (ofList (T j.castSucc)) (ofList (T j.succ))) :
    ∃ c, Check i c ∧ Small n c := by
  obtain ⟨r, hr, hr'⟩ := ranks hw.2.1 hw.2.2.2.1
  have make (j : Fin (k + 1)) : ∃ z : Entry, z.1 = T j ∧ SmallEntry n z ∧ Ranked z.1 z.2.1 ∧
      (∀ hj : j.val < k, StepOk z.1 (T ⟨j.val + 1, by omega⟩) z.2.2.1 z.2.2.2) ∧
      (j.val = k → MapOk z.1 i.2.1 z.2.2.1 0) := by
    obtain ⟨v, ha, hs⟩ := hA j
    obtain ⟨a, ha', hb⟩ := ranks v ha
    by_cases hj : j.val < k
    · let x : Fin k := ⟨j.val, hj⟩
      obtain ⟨m, y, hm, hy, h⟩ := step_complete v (hA x.succ).1 hs.1 (hA x.succ).2.2.1 (hS x)
      exact ⟨(T j, a, m, y), rfl, ⟨hs, short_mono hb hs.1, hm, hy⟩, ha', fun _ => h,
        fun e => (hj.ne e).elim⟩
    · have ej : j = Fin.last k := Fin.ext (by simp; omega)
      subst j
      obtain ⟨e, hp, hl⟩ := hIso
      obtain ⟨m, hm, he⟩ := write_map ht hs.1 e
      exact ⟨(T (Fin.last k), a, m, 0), rfl, ⟨hs, short_mono hb hs.1, hm, Nat.zero_le _⟩,
        ha', fun h => (hj h).elim,
        fun _ => (map_iff v hw.2.1 m none).mpr ⟨e, he, hp, fun x _ => hl x⟩⟩
  choose z hz using make
  let l := List.ofFn z
  have hlen : l.length = k + 1 := List.length_ofFn
  have read (j : Fin (k + 1)) : entry l j.val = z j := by
    simp [entry, l, List.getD_eq_getElem?_getD, j.isLt, -List.ofFn_succ]
  refine ⟨(k, r, l), ?_, hkn, short_mono hr' ht, hlen.le.trans (Nat.succ_le_succ hkn), ?_⟩
  · refine ⟨hk, hlen, ?_, (rooted_iff hw.1).mpr hw.2.2.1.2, (rooted_iff hw.2.1).mpr hw.2.2.2.2,
      hr, ?_, ?_, ?_⟩
    · exact (congrArg Prod.fst (read 0)).trans ((hz 0).1.trans h₀)
    · intro j hj
      have h : j < k + 1 := hlen ▸ hj
      simpa only [read ⟨j, h⟩] using (hz ⟨j, h⟩).2.2.1
    · intro j _ hj
      have e₁ : entry l j = z ⟨j, by omega⟩ := read ⟨j, by omega⟩
      have e₂ : entry l (j + 1) = z ⟨j + 1, by omega⟩ := read ⟨j + 1, by omega⟩
      dsimp only
      rw [e₁, e₂, (hz ⟨j + 1, by omega⟩).1]
      exact (hz ⟨j, by omega⟩).2.2.2.1 hj
    · have e : entry l k = z (Fin.last k) := read (Fin.last k)
      dsimp only
      rw [e]
      exact (hz _).2.2.2.2 rfl
  · intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    exact (hz j).2.1

/-! ### Bounding labels and writing a short certificate -/

private theorem table_read {t : Table} (h : Valid t) : table (ofList t) = t := by
  apply List.ext_getElem (by simp [table, ofList])
  intro j _ hj
  have e := row t h ⟨j, hj⟩
  simpa [table, List.getD_eq_getElem?_getD, hj, ofList] using e.symm

private theorem label_bits {x : Bits} {t : Table} (hx : bitDecode x = some t)
    (j : Fin (ofList t).n) : ((ofList t).label j).size ≤ x.length + 1 := by
  have hb := sum_le_of_decode (fun a : ℕ × ℕ => a.2.size) (by
    intro b a ha
    obtain ⟨p, q, rfl, _, hq⟩ := decoded_pair_parts ha
    have h : decodeNat q = a.2 := Option.some.inj hq
    rw [← h, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, List.length_append,
      length_delimit]
    have := Cslib.Complexity.FramedCNF.length_normalizeNat_le q
    omega) hx
  have hm : ((ofList t).label j).size ∈ t.map (fun a => a.2.size) :=
    List.mem_map.mpr ⟨_, List.getElem_mem (show j.val < t.length from j.isLt), rfl⟩
  exact (List.single_le_sum (fun a _ => Nat.zero_le a) _ hm).trans (hb.trans (Nat.le_succ _))

private theorem complete {x : Bits} {i : Inst} (hx : bitDecode x = some i) (hw : WellFormed i)
    (hf : UnorderedTreeEditDistanceFeasible i) : ∃ c, Check i c ∧ Small (3 * (x.length + 1)) c := by
  obtain ⟨k, hk, hb, P, h₀, ⟨e, hp, hl⟩, hA, hS⟩ := short_path hw hf
  have h₁ : i.1.length ≤ x.length := decoded_fst_list_length_le hx
  have h₂ : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  let n := 3 * (x.length + 1)
  let f (a : ℕ) := if a.size ≤ n then a else 0
  have fixed {t : Table} {s : Bits} (hs : bitDecode s = some t) (hs' : s.length ≤ x.length) :
      paint f (ofList t) = ofList t := by
    apply labeled_ext (F := paint f (ofList t)) (G := ofList t) rfl
    intro j
    have hj : ((ofList t).label j).size ≤ n := (label_bits hs j).trans (by unfold n; omega)
    exact Prod.ext rfl (ite_eq_left hj)
  have left : paint f (ofList i.1) = ofList i.1 :=
    fixed (decode_pair_fields hx).1 (by have := length_frames x; omega)
  have right : paint f (ofList i.2.1) = ofList i.2.1 :=
    fixed (decode_pair_fields (decode_pair_fields hx).2).1 (by
      have := length_frames (afterFrame x); have := length_frames x; omega)
  have count (j : Fin (k + 1)) : (P j).n ≤ i.1.length + j.val := by
    induction j using Fin.induction with
    | zero => rw [h₀]; exact le_rfl
    | succ j ih => exact (growth (hS j)).trans (Nat.succ_le_succ ih)
  refine write_path hw hk (by omega) (by omega) (fun j => table (paint f (P j))) ?_ ?_ ?_ ?_
  · rw [h₀, left, table_read hw.1]
  · rw [read_table]
    have hi : Iso (paint f (P (Fin.last k))) (paint f (ofList i.2.1)) :=
      ⟨e, hp, fun j => congrArg f (hl j)⟩
    rwa [right] at hi
  · intro j
    rw [read_table]
    have hj : (P j).n ≤ n := by have := count j; unfold n; omega
    refine ⟨valid_table _, hA j, ?_⟩
    simp only [SmallTable, table, List.length_ofFn, List.mem_ofFn]
    refine ⟨hj, ?_⟩
    rintro _ ⟨y, rfl⟩
    refine ⟨(pc_le _).trans hj, ?_⟩
    change (f ((P j).label y)).size ≤ n
    unfold f
    split_ifs with h
    · exact h
    · exact Nat.zero_le _
  · intro j
    rw [read_table, read_table]
    exact paint_step f (hS j)

private theorem list_cost {α : Type} [BitstringEncoding α] {l : List α} {n m : ℕ}
    (hn : l.length ≤ n) (hm : ∀ a ∈ l, (bitEncode a).length ≤ m) :
    (bitEncode l).length ≤ n * (2 * m + 1) := by
  refine le_trans ?_ (Nat.mul_le_mul_right (2 * m + 1) hn)
  clear hn
  induction l with
  | nil => change 0 ≤ _; exact Nat.zero_le _
  | cons a l ih =>
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.succ_mul l.length]
    have := hm a List.mem_cons_self
    have := ih fun _ h => hm _ (List.mem_cons_of_mem _ h)
    omega

private theorem pair_cost {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  rw [List.length_append, length_delimit]

private theorem cost {n : ℕ} {c : Cert} (h : Small n c) :
    (bitEncode c).length ≤ 100 * (n + 1) ^ 3 := by
  have hv (v : Vec) (hs : Short n v) : (bitEncode v).length ≤ (n + 1) * (2 * (n + 1) + 1) :=
    bounded_nat_list_encode_length_le _ _ hs.1 (fun x hx => Nat.lt_succ_of_le (hs.2 x hx))
  have hn (a : ℕ) (ha : a ≤ n) : (bitEncode a).length ≤ n := by
    rw [BinaryNatEncoding.bitEncode_nat, BinaryNatEncoding.length_encodeNat]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans ha
  have he (z : Entry) (hz : SmallEntry n z) : (bitEncode z).length ≤ 40 * (n + 1) ^ 2 := by
    obtain ⟨t, a, b, y⟩ := z
    obtain ⟨⟨ht, hw⟩, ha, hb, hy⟩ := hz
    have ht' : (bitEncode t).length ≤ n * (2 * (3 * n + 1) + 1) := by
      refine list_cost ht ?_
      intro p hp
      obtain ⟨h₁, h₂⟩ := hw p hp
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      have : p.1.size ≤ n := (Nat.size_le.mpr Nat.lt_two_pow_self).trans h₁
      omega
    rw [pair_cost, pair_cost, pair_cost]
    nlinarith [hv a ha, hv b hb, hn y hy]
  rcases c with ⟨k, v, l⟩
  obtain ⟨hk, hr, hl, hE⟩ := h
  have hL := list_cost hl (fun z hz => he z (hE z hz))
  rw [pair_cost, pair_cost]
  nlinarith [hn k hk, hv v hr, Nat.zero_le (n ^ 3)]

/-! ### Polynomial running time of the local checks -/

section
variable {α : Type} [BitstringEncoding α]
variable {t u : α → List (ℕ × ℕ)} {m : α → List ℕ} {d b v : α → ℕ}

private theorem idx : Reads (fun z : α × ℕ => z.2) := Reads.var.snd

private theorem testRanked (ht : Reads t) (hm : Reads m) : Tests fun a => Ranked (t a) (m a) := by
  unfold Ranked
  refine Tests.and (ht.each ?_) (ht.each ?_)
  · exact (ht.up.get idx (0, 0)).fst.le ht.up.len
  · refine ht.up.each ?_
    exact ((ht.up.up.get idx.up (0, 0)).fst.eq idx.succ).imp
      ((hm.up.up.get idx 0).lt (hm.up.up.get idx.up 0))

private theorem testRooted (ht : Reads t) : Tests fun a => Rooted (t a) := by
  unfold Rooted
  refine ht.someIdx (Tests.and ?_ (ht.up.each ?_))
  · exact (ht.up.get idx (0, 0)).fst.eq (.const 0)
  · exact ((ht.up.up.get idx (0, 0)).fst.eq (.const 0)).imp (idx.eq idx.up)

private theorem testEq (ht : Reads t) (hu : Reads u) : Tests fun a => t a = u a := by
  have ext (x y : Table) : x = y ↔ x.length = y.length ∧ ∀ j < x.length,
      (x.getD j (0, 0)).1 = (y.getD j (0, 0)).1 ∧ (x.getD j (0, 0)).2 = (y.getD j (0, 0)).2 := by
    constructor
    · rintro rfl; simp
    · rintro ⟨hl, h⟩
      apply List.ext_getElem hl
      intro j hx hy
      simpa [List.getD_eq_getElem?_getD, hx, hy, Prod.ext_iff] using h j hx
  simp_rw [ext]
  have x := ht.up.get idx (0, 0)
  have y := hu.up.get idx (0, 0)
  exact (ht.len.eq hu.len).and (ht.each (r := fun a j =>
    ((t a).getD j (0, 0)).1 = ((u a).getD j (0, 0)).1 ∧
    ((t a).getD j (0, 0)).2 = ((u a).getD j (0, 0)).2)
    ((x.fst.eq y.fst).and (x.snd.eq y.snd)))

private theorem readImage (hm : Reads m) (hd : Reads d) : Reads fun a => image (m a) (d a) :=
  hm.get hd.succ 0

private theorem readLift (hm : Reads m) (hd : Reads d) : Reads fun a => liftCode (m a) (d a) :=
  (hd.eq (.const 0)).branch (.const 0) (hm.get hd 0).succ

private theorem testLink (ht : Reads t) (hu : Reads u) (hm : Reads m)
    (hd : Reads d) (hb : Reads b) (hv : Reads v) :
    Tests fun a => Link (t a) (u a) (m a) (d a) (b a) (v a) := by
  have i := readImage hm.up idx
  have a := hu.up.get idx (0, 0)
  have z := ht.up.get i (0, 0)
  unfold Link
  refine Tests.and (hu.each ?_) (Tests.and (hu.each ?_) (Tests.and (hu.each ?_)
    (Tests.and (ht.each ?_) (Tests.and (hu.each ?_) (hu.each ?_)))))
  · exact i.lt ht.up.len
  · refine hu.up.each ?_
    exact (i.up.eq (readImage hm.up.up idx)).imp (idx.up.eq idx)
  · exact (i.succ.eq hd.up).neg
  · refine (idx.succ.eq hd.up).neg.imp (hu.up.someIdx ?_)
    exact (readImage hm.up.up idx).eq idx.up
  · exact (idx.succ.eq hv.up).neg.imp (a.snd.eq z.snd)
  · exact (readLift hm.up a.fst).eq ((z.fst.eq hd.up).branch hb.up z.fst)

private theorem testMap (ht : Reads t) (hu : Reads u) (hm : Reads m) (hv : Reads v) :
    Tests fun a => MapOk (t a) (u a) (m a) (v a) :=
  testLink ht hu hm (.const 0) (.const 0) hv

private theorem testDel (ht : Reads t) (hu : Reads u) (hm : Reads m) (hv : Reads v) :
    Tests fun a => DelOk (t a) (u a) (m a) (v a) :=
  (hv.lt ht.len).and (testLink ht hu hm hv.succ (ht.get hv (0, 0)).fst (.const 0))

private theorem testStep (ht : Reads t) (hu : Reads u) (hm : Reads m) (hv : Reads v) :
    Tests fun a => StepOk (t a) (u a) (m a) (v a) :=
  ((hv.lt hu.len).and (testMap ht hu hm hv.succ)).or
    ((testDel ht hu hm hv).or (testDel hu ht hm hv))

private theorem readEntry {l : α → List Entry} (hl : Reads l) (hd : Reads d) :
    Reads fun a => entry (l a) (d a) := hl.get hd ([], [], [], 0)

end

private theorem testCheck : Tests fun z : Inst × Cert => Check z.1 z.2 := by
  have h : Reads (fun z : Inst × Cert => z) := .var
  have ht := h.fst.fst
  have hu := h.fst.snd.fst
  have hk := h.snd.fst
  have hl := h.snd.snd.snd
  have hz := readEntry hl.up idx
  have hn := readEntry hl.up idx.succ
  have he := readEntry hl hk
  unfold Check
  refine (hk.le h.fst.snd.snd).and ((hl.len.eq hk.succ).and
    ((testEq (readEntry hl (.const 0)).fst ht).and ((testRooted ht).and ((testRooted hu).and
      ((testRanked hu h.snd.snd.fst).and (Tests.and (hl.each ?_) (Tests.and (hl.each ?_)
        (testMap he.fst hu he.snd.snd.fst (.const 0)))))))))
  · exact testRanked hz.fst hz.snd.fst
  · exact (idx.lt hk.up).imp (testStep hz.fst hn.fst hz.snd.snd.fst hz.snd.snd.snd)

/-! ### The bitstring verifier and membership theorem -/

private theorem verifier : ∃ V : Bits × Bits → Bool, IsPolyTime V ∧ ∀ x w,
    V (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Check i c := by
  obtain ⟨g, hg, he⟩ := testCheck
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have tn := polyDecodable_nat
  have tt : PolyDecodable Table := polyDecodable_list (polyDecodable_prod tn tn)
  have tv : PolyDecodable Vec := polyDecodable_list tn
  have ti : PolyDecodable Inst := polyDecodable_prod tt (polyDecodable_prod tt tn)
  have tc : PolyDecodable Cert := polyDecodable_prod tn (polyDecodable_prod tv
    (polyDecodable_list (polyDecodable_prod tt (polyDecodable_prod tv (polyDecodable_prod tv tn)))))
  let V (z : Bits × Bits) := (bitDecode (α := Inst) z.1).isSome &&
    (bitDecode (α := Cert) z.2).isSome && g (pack z.1 z.2)
  refine ⟨V, ?_, ?_⟩
  · have h := combine Bool.and (combine Bool.and (ti _ hx) (tc _ hw)) ((polyPack hx hw).comp hg)
    refine polyFromRaw h ?_
    rintro ⟨x, w⟩
    have eq : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [V, eq, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode, pack]
  · intro x w
    cases hi : bitDecode (α := Inst) x with
    | none => simp [V, hi]
    | some i =>
      cases hc : bitDecode (α := Cert) w with
      | none => simp [V, hc]
      | some c => simpa [V, hi, hc] using he _ (i, c) (pair_read hi hc)

/-- **UNORDERED TREE EDIT DISTANCE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem unorderedTreeEditDistance_mem_NP :
    unorderedTreeEditDistanceDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨V, hv, he⟩ := verifier
  refine ⟨Polynomial.C 100 * (Polynomial.C 3 * (Polynomial.X + 1) + 1) ^ 3, V, hv, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [unorderedTreeEditDistanceDec, hx, he]
  | some i =>
    simp only [unorderedTreeEditDistanceDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hs⟩ := complete hx hw hf
      exact ⟨bitEncode c, by simpa using cost hs,
        (he _ _).mpr ⟨i, c, hx, bitDecode_bitEncode _, hc⟩⟩
    · rintro ⟨w, _, h⟩
      obtain ⟨i', c, hx', _, hc⟩ := (he _ _).mp h
      cases Option.some.inj (hx.symm.trans hx')
      exact sound hc

end MetaMathlibExt.Complexity.NPComplete.UnorderedTreeEditDistance
