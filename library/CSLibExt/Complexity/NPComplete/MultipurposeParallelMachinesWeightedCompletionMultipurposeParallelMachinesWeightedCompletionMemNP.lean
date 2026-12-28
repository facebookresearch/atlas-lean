/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipurposeParallelMachinesWeightedCompletionDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.OfFn

/-!
# Multipurpose parallel-machine scheduling with weighted completion times belongs to NP

* `multipurposeParallelMachinesWeightedCompletion_mem_NP`
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelMachinesWeightedCompletion

section Helpers

open BitstringEncoding BinaryNatEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MaximumWeightConnectedSubgraph (frames_of_decode size_decodeNat_le length_encode_list_le)
open MultiPurposeJobShopThreeJobs (Operation opLength eligible IsMPMJobShopSchedule MPMWellFormed)
open MultipurposeParallelTwoMachinesWeightedCompletion
  (MultipurposeParallelTwoMachinesWeightedCompletionInstance
    MultipurposeParallelTwoMachinesWeightedCompletionFeasible weight)

private abbrev Inst := MultipurposeParallelTwoMachinesWeightedCompletionInstance
private abbrev Job := List (ℕ × List ℕ)
private abbrev Row := ℕ × ℕ × ℕ
private abbrev Input := Inst × List Row
private abbrev Bits := List Bool

private abbrev jobs (i : Inst) : List Job := i.1.2.1
private def entry (i : Inst) (j : ℕ) : ℕ × List ℕ := ((jobs i).getD j []).getD 0 (0, [])
private def row (c : List Row) (j : ℕ) : Row := c.getD j (0, 0, 0)
private def finish (i : Inst) (c : List Row) (j : ℕ) : ℕ := (row c j).2.1 + (entry i j).1
private def charge (i : Inst) (c : List Row) (j : ℕ) : ℕ := i.2.getD j 0 * finish i c j

private def Compatible (i : Inst) (c : List Row) (j k : ℕ) : Prop :=
  j ≠ k → (row c j).1 = (row c k).1 → 0 < (entry i j).1 → 0 < (entry i k).1 →
    finish i c j ≤ (row c k).2.1 ∨ finish i c k ≤ (row c j).2.1

private def Accepts (i : Inst) (c : List Row) : Prop :=
  WellFormed i ∧ c.length = (jobs i).length ∧ (row c 0).2.2 ≤ i.1.2.2 ∧
  ∀ j ∈ List.range (jobs i).length, (row c j).1 ∈ (entry i j).2 ∧
    (row c j).2.2 = charge i c j + (row c (j + 1)).2.2 ∧
    ∀ k ∈ List.range (jobs i).length, Compatible i c j k

variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]

private def Field (f : A → B) : Prop :=
  ∃ read : Bits → Bits, IsPolyTime read ∧
    ∀ s a, bitDecode s = some a → bitDecode (read s) = some (f a)

private def Test (P : A → Prop) : Prop :=
  ∃ run : Bits → Bool, IsPolyTime run ∧
    ∀ s a, bitDecode s = some a → (run s = true ↔ P a)

private theorem contextField : Field (id : A → A) :=
  ⟨id, ⟨Turing.idComputableInPolyTime _⟩, fun _ _ h => h⟩

private theorem decodePack {a : A} {b : B} {s t : Bits} (hs : bitDecode s = some a)
    (ht : bitDecode t = some b) : bitDecode (delimit s ++ t) = some (a, b) := by
  rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
  simp only [Option.bind_some, hs, ht, Option.map_some]

variable {D : Type} [BitstringEncoding D]

private theorem Field.left {f : A → B × D} (h : Field f) : Field fun a => (f a).1 := by
  rcases h with ⟨read, hp, hc⟩
  exact ⟨firstFrame ∘ read, hp.comp polyFirstFrame, fun s a hs => (decode_pair_fields
    (hc s a hs)).1⟩

private theorem Field.right {f : A → B × D} (h : Field f) : Field fun a => (f a).2 := by
  rcases h with ⟨read, hp, hc⟩
  exact ⟨afterFrame ∘ read, hp.comp polyAfterFrame, fun s a hs => (decode_pair_fields
    (hc s a hs)).2⟩

private theorem Field.outer {f : A → B} (h : Field f) (D : Type) [BitstringEncoding D] :
    Field fun p : A × D => f p.1 := by
  rcases h with ⟨read, hp, hc⟩
  exact ⟨read ∘ firstFrame, polyFirstFrame.comp hp, fun s p hs =>
    hc _ p.1 (decode_pair_fields hs).1⟩

variable {P Q : A → Prop}

private theorem Test.congr (h : Test P) (hc : ∀ a, P a ↔ Q a) : Test Q := by
  rcases h with ⟨run, hp, hs⟩
  exact ⟨run, hp, fun s a hd => (hs s a hd).trans (hc a)⟩

private theorem Test.and (h : Test P) (k : Test Q) : Test fun a => P a ∧ Q a := by
  rcases h with ⟨u, hu, hup⟩
  rcases k with ⟨v, hv, hvp⟩
  refine ⟨fun s => u s && v s, IsPolyTime.combine Bool.and hu hv, ?_⟩
  intro s a h
  simp only [Bool.and_eq_true, hup s a h, hvp s a h]

private theorem Test.or (h : Test P) (k : Test Q) : Test fun a => P a ∨ Q a := by
  rcases h with ⟨u, hu, hup⟩
  rcases k with ⟨v, hv, hvp⟩
  refine ⟨fun s => u s || v s, IsPolyTime.combine Bool.or hu hv, ?_⟩
  intro s a h
  simp only [Bool.or_eq_true, hup s a h, hvp s a h]

private theorem Test.not (h : Test P) : Test fun a => ¬ P a := by
  rcases h with ⟨u, hu, hup⟩
  exact ⟨fun s => !u s, polyNotB hu, fun s a hs => by simp [← hup s a hs]⟩

private theorem Test.imp (h : Test P) (k : Test Q) : Test fun a => P a → Q a := by
  classical
  exact (h.not.or k).congr fun _ => or_iff_not_imp_left.trans (by simp)

private theorem fieldCompare {f g : A → ℕ} (hf : Field f) (hg : Field g)
    (R : ℕ → ℕ → Prop) [DecidableRel R]
    (ht : ∀ {u v : Bits → Bits}, IsPolyTime u → IsPolyTime v →
      IsPolyTime fun s => decide (R (decodeNat (u s)) (decodeNat (v s)))) :
    Test fun a => R (f a) (g a) := by
  rcases hf with ⟨u, hu, huf⟩
  rcases hg with ⟨v, hv, hvg⟩
  refine ⟨_, ht hu hv, fun s a hs => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (huf s a hs), Option.some.inj (hvg s a hs)]

private theorem Field.eq {f g : A → ℕ} (hf : Field f) (hg : Field g) :
    Test fun a => f a = g a :=
  fieldCompare hf hg Eq polyNatEq

private theorem Field.lt {f g : A → ℕ} (hf : Field f) (hg : Field g) :
    Test fun a => f a < g a :=
  fieldCompare hf hg (· < ·) polyNatLt

private theorem Field.le {f g : A → ℕ} (hf : Field f) (hg : Field g) :
    Test fun a => f a ≤ g a :=
  (hg.lt hf).not.congr fun _ => not_lt

private theorem Field.all {l : A → List B} (hl : Field l) {R : A × B → Prop}
    (hr : Test R) : Test fun a => ∀ b ∈ l a, R (a, b) := by
  classical
  rcases hl with ⟨read, hread, hd⟩
  rcases hr with ⟨run, hrun, hs⟩
  refine ⟨fun s => allF (fun t b => run (delimit t ++ b)) s (read s),
    polyAllF ((polyPack polyFirstFrame polyAfterFrame).comp hrun)
      ⟨Turing.idComputableInPolyTime _⟩ hread, ?_⟩
  intro s a ha
  dsimp only
  rw [allF_decode (hd s a ha) (Q := fun b => decide (R (a, b))) (fun t b hb =>
    Bool.eq_iff_iff.mpr (by simp [hs _ _ (decodePack ha hb)]))]
  simp

private theorem Field.any {l : A → List B} (hl : Field l) {R : A × B → Prop}
    (hr : Test R) : Test fun a => ∃ b ∈ l a, R (a, b) :=
  (hl.all hr.not).not.congr fun _ => by simp

private theorem Field.count {l : A → List B} {f : A → ℕ} (hl : Field l) (hf : Field f) :
    Test fun a => (l a).length = f a := by
  rcases hl with ⟨read, hp, hd⟩
  rcases hf with ⟨want, hw, hr⟩
  refine ⟨_, polyFrameCountEq hw hp, fun s a ha => ?_⟩
  rw [frameCountEq_decode (hd s a ha), decide_eq_true_eq, Option.some.inj (hr s a ha)]

private theorem Field.sameLength {l : A → List B} {m : A → List D}
    (hl : Field l) (hm : Field m) : Test fun a => (l a).length = (m a).length := by
  rcases hl with ⟨x, hx, hX⟩
  rcases hm with ⟨y, hy, hY⟩
  refine ⟨_, polyAll2 (P := fun _ _ _ => true) (polyHead (polyConst [true]))
    (polyConst []) hx hy, fun s a ha => ?_⟩
  rw [all2_decode (hX s a ha) (hY s a ha) (Q := fun _ _ => true) (by intros; rfl)]
  simp

private theorem fieldConst (b : B) : Field (fun _ : A => b) :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode b⟩

private theorem fieldGetD {l : A → List B} {j : A → ℕ}
    (hl : Field l) (hj : Field j) (d : B) : Field fun a => (l a).getD (j a) d := by
  obtain ⟨s, hs, hL⟩ := hl
  obtain ⟨t, ht, hJ⟩ := hj
  refine ⟨_, polyIte (polyFrameLt ht hs) (polyFrameAt ht hs) (polyConst (bitEncode d)), ?_⟩
  intro x a hx
  have h := hL x a hx
  have hj' : decodeNat (t x) = j a := Option.some.inj (hJ x a hx)
  change bitDecode (if frameLt (t x) (s x) then frameAt (t x) (s x) else bitEncode d) = _
  rw [frameLt_decode h, hj']
  by_cases hj : j a < (l a).length
  · simp only [hj, decide_true, ite_true, List.getD_eq_getElem _ _ hj]
    have hn : decodeNat (t x) < (l a).length := hj' ▸ hj
    simpa only [hj'] using frameAt_decode h hn
  · simp [hj, List.getD]

private theorem fieldAdd {a b : A → ℕ} (ha : Field a) (hb : Field b) :
    Field fun x => a x + b x := by
  obtain ⟨f, hf, hF⟩ := ha
  obtain ⟨g, hg, hG⟩ := hb
  refine ⟨_, polyEncodeAdd hf hg, fun s x hs => ?_⟩
  rw [Option.some.inj (hF s x hs), Option.some.inj (hG s x hs)]
  exact bitDecode_bitEncode (a x + b x)

private theorem fieldMul {a b : A → ℕ} (ha : Field a) (hb : Field b) :
    Field fun x => a x * b x := by
  obtain ⟨f, hf, hF⟩ := ha
  obtain ⟨g, hg, hG⟩ := hb
  refine ⟨_, polyEncodeMul hf hg, fun s x hs => ?_⟩
  rw [Option.some.inj (hF s x hs), Option.some.inj (hG s x hs)]
  exact bitDecode_bitEncode (a x * b x)

private theorem fieldRange {l : A → List B} (hl : Field l) :
    Field fun a => List.range (l a).length := by
  obtain ⟨f, hf, hd⟩ := hl
  have hm : IsPolyTime frameMarks := polyScan marksStep (fun _ => []) false
  have h := polyTabulate (hf.comp hm) (polyConst [])
    (f := fun s _ => delimit (encodeNat s.length))
    (polyFirstFrame.comp CardinalitySubsetSum.polyFramedLength)
  refine ⟨_, h, fun s a ha => ?_⟩
  obtain ⟨bs, hbs, hrel⟩ := frames_of_decode (hd s a ha)
  have hn : (frameMarks (f s)).length = (l a).length := by
    rw [hbs, frameMarks_frames, List.length_replicate, hrel.length_eq]
  simp only [Function.comp_apply, hn, List.length_replicate, List.flatMap_def]
  have he : bitEncode (List.range (l a).length) =
      ((List.range (l a).length).map (fun j => delimit (encodeNat j))).flatten := by
    change (((List.range (l a).length).map encodeNat).map delimit).flatten = _
    simp only [List.map_map, Function.comp_def]
  rw [← he, bitDecode_bitEncode]

private theorem emptyTest {l : A → List B} (hl : Field l) : Test fun a => (l a).isEmpty :=
  (hl.count (fieldConst 0)).congr fun _ => by simp

private theorem natMember {l : A → List ℕ} {a : A → ℕ} (hl : Field l) (ha : Field a) :
    Test fun x => a x ∈ l x :=
  (hl.any ((ha.outer ℕ).eq (contextField (A := A × ℕ)).right)).congr fun _ => by simp

private theorem wellFormedTest : Test WellFormed := by
  have i := contextField (A := Inst)
  have m := i.left.left
  have js : Field jobs := i.left.right.left
  have j := (contextField (A := Inst × Job)).right
  have o := fieldGetD j (fieldConst 0) ((0, []) : ℕ × List ℕ)
  have M := (contextField (A := (Inst × Job) × ℕ)).right
  have hm := (m.outer Job).outer ℕ
  have localCheck := (j.count (fieldConst 1)).and <| (emptyTest o.right).not.and <|
    o.right.all (((fieldConst 1).le M).and (M.le hm))
  refine (((fieldConst 0).lt m).and ((i.right.sameLength js).and (js.all localCheck))).congr
    fun a => ?_
  have singleton : ∀ j : Job, j.length = 1 → ∃ p, j = [p] := by
    intro j h
    cases j with
    | nil => simp at h
    | cons p tl =>
      obtain rfl : tl = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
      exact ⟨p, rfl⟩
  change (0 < a.1.1 ∧ a.2.length = (jobs a).length ∧
    ∀ j ∈ jobs a, j.length = 1 ∧ ¬ (j.getD 0 (0, [])).2.isEmpty ∧
      ∀ m ∈ (j.getD 0 (0, [])).2, 1 ≤ m ∧ m ≤ a.1.1) ↔ WellFormed a
  constructor
  · rintro ⟨hm, hw, hj⟩
    refine ⟨⟨⟨rfl, ?_, ?_, ?_⟩, hm, fun j h => (hj j h).1⟩, hw⟩
    · intro j h
      obtain ⟨p, rfl⟩ := singleton _ (hj j h).1
      simp
    · intro j h p hp
      obtain ⟨q, rfl⟩ := singleton _ (hj j h).1
      obtain rfl : p = q := by simpa using hp
      simpa using (hj [p] h).2.1
    · intro j h p hp M hM
      obtain ⟨q, rfl⟩ := singleton _ (hj j h).1
      obtain rfl : p = q := by simpa using hp
      exact (hj [p] h).2.2 M hM
  · rintro ⟨⟨⟨-, -, he, hM⟩, hm, hj⟩, hw⟩
    refine ⟨hm, hw, fun j h => ⟨hj j h, ?_⟩⟩
    obtain ⟨p, rfl⟩ := singleton _ (hj j h)
    exact ⟨by simpa using he [p] h p List.mem_cons_self, hM [p] h p List.mem_cons_self⟩

private theorem rowField {c : A → List Row} {j : A → ℕ} (hc : Field c) (hj : Field j) :
    Field fun a => row (c a) (j a) :=
  fieldGetD hc hj (0, 0, 0)

private theorem entryField {i : A → Inst} {j : A → ℕ} (hi : Field i) (hj : Field j) :
    Field fun a => entry (i a) (j a) :=
  fieldGetD (fieldGetD hi.left.right.left hj []) (fieldConst 0) (0, [])

private theorem compatibleTest : Test fun p : (Input × ℕ) × ℕ =>
    Compatible p.1.1.1 p.1.1.2 p.1.2 p.2 := by
  have t := contextField (A := (Input × ℕ) × ℕ)
  have i := t.left.left.left
  have c := t.left.left.right
  have j := t.left.right
  have k := t.right
  have r := rowField c j
  have s := rowField c k
  have p := (entryField i j).left
  have q := (entryField i k).left
  exact (j.eq k).not.imp <| (r.left.eq s.left).imp <| ((fieldConst 0).lt p).imp <|
    ((fieldConst 0).lt q).imp <|
    ((fieldAdd r.right.left p).le s.right.left).or ((fieldAdd s.right.left q).le r.right.left)

private theorem acceptTest : Test fun p : Input => Accepts p.1 p.2 := by
  have t := contextField (A := Input)
  have i := t.left
  have c := t.right
  have js := i.left.right.left
  have T := contextField (A := Input × ℕ)
  have I := T.left.left
  have C := T.left.right
  have j := T.right
  have r := rowField C j
  have e := entryField I j
  have next := rowField C (fieldAdd j (fieldConst 1))
  have cost := fieldMul (fieldGetD I.right j 0) (fieldAdd r.right.left e.left)
  obtain ⟨f, hf, H⟩ := wellFormedTest
  have wf : Test fun p : Input => WellFormed p.1 :=
    ⟨_, polyFirstFrame.comp hf, fun _ _ h => H _ _ (decode_pair_fields h).1⟩
  exact wf.and <| (c.sameLength js).and <|
    ((rowField c (fieldConst 0)).right.right.le i.left.right.right).and <|
    (fieldRange js).all <| (natMember e.right r.left).and <|
    (r.right.right.eq (fieldAdd cost next.right.right)).and <|
    (fieldRange I.left.right.left).all compatibleTest

private theorem verifier : ∃ V : Bits × Bits → Bool, IsPolyTime V ∧
    ∀ x w, V (x, w) = true ↔
      ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Accepts i c := by
  obtain ⟨f, hf, H⟩ := acceptTest
  let V (q : Bits × Bits) :=
    (bitDecode (α := Inst) q.1).isSome && (bitDecode (α := List Row) q.2).isSome &&
      f (delimit q.1 ++ q.2)
  have unframe : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp unframe
  have w := polyAfterFrame.comp unframe
  have N := polyDecodable_nat
  have J := polyDecodable_list (polyDecodable_prod N (polyDecodable_list N))
  have I := polyDecodable_prod (polyDecodable_prod N (polyDecodable_prod (polyDecodable_list J) N))
    (polyDecodable_list N)
  have C := polyDecodable_list (polyDecodable_prod N (polyDecodable_prod N N))
  refine ⟨V, polyFromRaw (IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and (I _ x) (C _ w)) ((polyPack x w).comp hf)) ?_, ?_⟩
  · rintro ⟨a, b⟩
    simp only [V, Function.comp_apply, show bitEncode (a, b) = delimit (bitEncode a) ++
      bitEncode b from rfl, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  · intro a b
    cases ha : bitDecode (α := Inst) a with
    | none => simp [V, ha]
    | some i =>
      cases hb : bitDecode (α := List Row) b with
      | none => simp [V, ha, hb]
      | some c => simpa [V, ha, hb] using H _ (i, c) (decodePack ha hb)

private abbrev Idx (i : Inst) := Fin (jobs i).length

private def opEquiv (i : Inst) (h : WellFormed i) : Idx i ≃ Operation i.1 where
  toFun j := ⟨j, ⟨0, by
    have hl : (i.1.2.1.get j).length = 1 := h.1.2.2 _ (List.get_mem _ j)
    exact (congrArg (0 < ·) hl).mpr Nat.zero_lt_one⟩⟩
  invFun t := t.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨j, k⟩
    have h₁ := h.1.2.2 _ (List.get_mem (l := jobs i) j)
    have hk := k.isLt
    change k.val < ((jobs i).get j).length at hk
    have he : k.val = 0 := by omega
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      apply Fin.ext
      exact he.symm

private theorem entry_eq (i : Inst) (h : WellFormed i) (j : Idx i) :
    entry i j = (opLength i.1 (opEquiv i h j), eligible i.1 (opEquiv i h j)) := by
  unfold entry opLength eligible
  rw [List.getD_eq_getElem _ _ j.isLt]
  rw [List.getD_eq_getElem _ _ (h.1.2.2 _ (List.get_mem ..) ▸ Nat.zero_lt_one)]
  rfl

private theorem schedule_iff (i : Inst) (hw : WellFormed i) (a s : Operation i.1 → ℕ) :
    IsMPMJobShopSchedule i.1 a s ↔
      (∀ j : Idx i, a (opEquiv i hw j) ∈ (entry i j).2) ∧
      ∀ j k : Idx i, j ≠ k → a (opEquiv i hw j) = a (opEquiv i hw k) →
        0 < (entry i j).1 → 0 < (entry i k).1 →
        s (opEquiv i hw j) + (entry i j).1 ≤ s (opEquiv i hw k) ∨
          s (opEquiv i hw k) + (entry i k).1 ≤ s (opEquiv i hw j) := by
  constructor
  · rintro ⟨he, hd, -⟩
    refine ⟨fun j => ?_, fun j k hne hm => ?_⟩
    · rw [entry_eq i hw j]
      exact he _
    · rw [entry_eq i hw j, entry_eq i hw k]
      exact hd _ _ (fun h => hne ((opEquiv i hw).injective h)) hm
  · rintro ⟨he, hd⟩
    refine ⟨?_, ?_, ?_⟩
    · intro t
      obtain ⟨j, rfl⟩ := (opEquiv i hw).surjective t
      simpa only [entry_eq i hw j] using he j
    · intro t u
      obtain ⟨j, rfl⟩ := (opEquiv i hw).surjective t
      obtain ⟨k, rfl⟩ := (opEquiv i hw).surjective u
      intro hne hm
      simpa only [entry_eq i hw j, entry_eq i hw k] using
        hd j k (fun h => hne (congrArg (opEquiv i hw) h)) hm
    · intro j k k' h
      have hk := k'.isLt
      have hl : (i.1.2.1.get j).length = 1 := hw.1.2.2 _ (List.get_mem _ j)
      omega

private theorem sum_charge (i : Inst) (hw : WellFormed i) (c : List Row) :
    ∑ j ∈ Finset.range (jobs i).length, charge i c j =
      ∑ t : Operation i.1, weight i t.1 * ((row c t.1).2.1 + opLength i.1 t) := by
  rw [← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_equiv (opEquiv i hw)
  intro j
  simp only [charge, finish, entry_eq i hw j]
  rfl

private theorem sum_eq_suffix (f g : ℕ → ℕ) {n : ℕ} (h : ∀ j < n, g j = f j + g (j + 1)) :
    (∑ j ∈ Finset.range n, f j) + g n = g 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_assoc, ← h n (Nat.lt_succ_self n)]
    exact ih fun j hj => h j (Nat.lt_succ_of_lt hj)

private theorem sound {i : Inst} {c : List Row} (h : Accepts i c) :
    WellFormed i ∧ MultipurposeParallelTwoMachinesWeightedCompletionFeasible i := by
  obtain ⟨hw, hl, hK, hc⟩ := h
  let a (t : Operation i.1) := (row c t.1).1
  let s (t : Operation i.1) := (row c t.1).2.1
  refine ⟨hw, a, s, (schedule_iff i hw a s).mpr ⟨?_, ?_⟩, ?_⟩
  · exact fun j => (hc j (List.mem_range.mpr j.isLt)).1
  · intro j k hne
    exact (hc j (List.mem_range.mpr j.isLt)).2.2 k (List.mem_range.mpr k.isLt)
      (fun h => hne (Fin.ext h))
  · change (∑ t : Operation i.1, weight i t.1 * ((row c t.1).2.1 + opLength i.1 t)) ≤ _
    rw [← sum_charge i hw c]
    have hs := sum_eq_suffix (charge i c) (fun j => (row c j).2.2)
      (fun j hj => (hc j (List.mem_range.mpr hj)).2.1)
    have hz : row c (jobs i).length = (0, 0, 0) := by
      simp [row, List.getD, List.getElem?_eq_none (by omega : c.length ≤ (jobs i).length)]
    rw [hz, Nat.add_zero] at hs
    exact hs.le.trans hK

-- Only positive-duration jobs occupy the machine. The new start of a job is the
-- sum of the durations of its earlier positive-duration jobs on that machine.
private theorem compact {J : Type} [Fintype J] (a s p : J → ℕ)
    (h : ∀ j k, j ≠ k → a j = a k → 0 < p j → 0 < p k →
      s j + p j ≤ s k ∨ s k + p k ≤ s j) :
    ∃ s' : J → ℕ, (∀ j, s' j ≤ s j ∧ s' j ≤ ∑ u, p u) ∧
      ∀ j k, j ≠ k → a j = a k → 0 < p j → 0 < p k →
        s' j + p j ≤ s' k ∨ s' k + p k ≤ s' j := by
  classical
  let before (j : J) := Finset.univ.filter fun u => a u = a j ∧ 0 < p u ∧ s u < s j
  let start (j : J) := ∑ u ∈ before j, p u
  have mem (j u : J) : u ∈ before j ↔ a u = a j ∧ 0 < p u ∧ s u < s j := by
    simp [before]
  have neTime {u v : J} (hne : u ≠ v) (hm : a u = a v)
      (hu : 0 < p u) (hv : 0 < p v) : s u ≠ s v := by
    have hd := h u v hne hm hu hv
    omega
  have addStart (j k : J) (hm : a j = a k) (hp : 0 < p j) (ht : s j < s k) :
      start j + p j ≤ start k := by
    have hn : j ∉ before j := by simp [mem]
    have hsub : insert j (before j) ⊆ before k := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact (mem _ _).2 ⟨hm, hp, ht⟩
      · obtain ⟨ha, hd, hh⟩ := (mem _ _).1 hu
        exact (mem _ _).2 ⟨ha.trans hm, hd, hh.trans ht⟩
    simpa only [start, Finset.sum_insert hn, Nat.add_comm (p j)] using
      Finset.sum_le_sum_of_subset hsub (f := p)
  have decrease : ∀ n (j : J), s j = n → 0 < p j → start j ≤ s j := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro j hj hpj
      by_cases hne : (before j).Nonempty
      · obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image (before j) s hne
        obtain ⟨ha, hp, ht⟩ := (mem _ _).1 hv
        have hsub : before j ⊆ insert v (before v) := by
          intro u hu
          by_cases he : u = v
          · exact Finset.mem_insert.mpr (Or.inl he)
          · obtain ⟨hm, hd, -⟩ := (mem _ _).1 hu
            have hm' := hm.trans ha.symm
            have hlt := lt_of_le_of_ne (hmax u hu) (neTime he hm' hd hp)
            exact Finset.mem_insert.mpr (Or.inr ((mem _ _).2 ⟨hm', hd, hlt⟩))
        have hb := Finset.sum_le_sum_of_subset hsub (f := p)
        rw [Finset.sum_insert (by simp [mem] : v ∉ before v)] at hb
        have hvt := ih (s v) (hj ▸ ht) v rfl hp
        have hend : s v + p v ≤ s j := by
          have hd := h v j (fun e => by simp [e] at ht) ha hp hpj
          omega
        exact hb.trans (by dsimp [start] at hvt; omega)
      · simp [start, Finset.not_nonempty_iff_eq_empty.mp hne]
  let s' (j : J) := if p j = 0 then 0 else start j
  refine ⟨s', fun j => ⟨?_, ?_⟩, ?_⟩
  · by_cases hp : p j = 0
    · simp [s', hp]
    · simpa [s', hp] using decrease (s j) j rfl (Nat.pos_of_ne_zero hp)
  · have hsub : before j ⊆ Finset.univ := Finset.subset_univ _
    have hsum := Finset.sum_le_sum_of_subset hsub (f := p)
    by_cases hp : p j = 0
    · simp [s', hp]
    · simpa [s', hp, start] using hsum
  · intro j k hne hm hj hk
    simp only [s', Nat.ne_of_gt hj, Nat.ne_of_gt hk, ite_false]
    rcases lt_or_gt_of_ne (neTime hne hm hj hk) with hlt | hlt
    · exact Or.inl (addStart j k hm hj hlt)
    · exact Or.inr (addStart k j hm.symm hk hlt)

private theorem boundedSchedule {i : Inst} (hw : WellFormed i)
    (hf : MultipurposeParallelTwoMachinesWeightedCompletionFeasible i) :
    ∃ a s : Operation i.1 → ℕ, IsMPMJobShopSchedule i.1 a s ∧
      (∀ t, s t ≤ ∑ j : Idx i, (entry i j).1) ∧
      (∑ t : Operation i.1, weight i t.1 * (s t + opLength i.1 t)) ≤ i.1.2.2 := by
  obtain ⟨a, s, hs, hK⟩ := hf
  obtain ⟨he, hd⟩ := (schedule_iff i hw a s).mp hs
  obtain ⟨r, hr, hsep⟩ := compact (a ∘ opEquiv i hw) (s ∘ opEquiv i hw)
    (fun j => (entry i j).1) hd
  let s' := r ∘ (opEquiv i hw).symm
  refine ⟨a, s', (schedule_iff i hw a s').mpr ⟨he, ?_⟩, ?_, ?_⟩
  · simpa only [s', Function.comp_apply, Equiv.symm_apply_apply] using hsep
  · intro t
    exact (hr ((opEquiv i hw).symm t)).2
  · refine le_trans (Finset.sum_le_sum fun t _ => Nat.mul_le_mul_left _
      (Nat.add_le_add_right ?_ _)) hK
    simpa [s'] using (hr ((opEquiv i hw).symm t)).1

private theorem complete {i : Inst} (hw : WellFormed i)
    (hf : MultipurposeParallelTwoMachinesWeightedCompletionFeasible i) :
    ∃ c, Accepts i c ∧ ∀ r ∈ c,
      r.1 ≤ i.1.1 ∧ r.2.1 ≤ (∑ j : Idx i, (entry i j).1) ∧ r.2.2 ≤ i.1.2.2 := by
  classical
  obtain ⟨a, s, hs, hb, hK⟩ := boundedSchedule hw hf
  obtain ⟨he, hd⟩ := (schedule_iff i hw a s).mp hs
  let e := opEquiv i hw
  let f (j : Idx i) := weight i j * (s (e j) + opLength i.1 (e j))
  let suffix (n : ℕ) := ∑ j : Idx i with n ≤ j.val, f j
  have allCost : (∑ j : Idx i, f j) ≤ i.1.2.2 :=
    (Fintype.sum_equiv e _ _ (fun _ => rfl)).le.trans hK
  have bound (n : ℕ) : suffix n ≤ i.1.2.2 :=
    (Finset.sum_le_sum_of_subset (Finset.filter_subset ..) (f := f)).trans allCost
  have next (j : Idx i) : suffix j = f j + suffix (j.val + 1) := by
    have eq : (Finset.univ.filter fun k : Idx i => j.val ≤ k.val) =
        insert j (Finset.univ.filter fun k : Idx i => j.val + 1 ≤ k.val) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h
        by_cases h' : k.val = j.val
        · exact Or.inl (Fin.ext h')
        · exact Or.inr (by omega)
      · rintro (rfl | h) <;> omega
    unfold suffix
    rw [eq, Finset.sum_insert (by simp)]
  let c := List.ofFn fun j : Idx i => (a (e j), s (e j), suffix j)
  have hl : c.length = (jobs i).length := List.length_ofFn
  have get (j : Idx i) : row c j = (a (e j), s (e j), suffix j) := by
    simp [row, c]
  have suf (j : ℕ) : (row c j).2.2 = suffix j := by
    by_cases hj : j < (jobs i).length
    · exact congrArg (fun r : Row => r.2.2) (get ⟨j, hj⟩)
    · have hempty : (Finset.univ.filter fun k : Idx i => j ≤ k.val) = ∅ := by
        ext k
        have hk := k.isLt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      simp [row, List.getD, List.getElem?_eq_none (by omega : c.length ≤ j), suffix, hempty]
  refine ⟨c, ⟨hw, hl, by rw [suf]; exact bound 0, ?_⟩, ?_⟩
  · intro j hj
    let J : Idx i := ⟨j, List.mem_range.mp hj⟩
    refine ⟨?_, ?_, ?_⟩
    · change (row c J).1 ∈ (entry i J).2
      rw [get J]
      exact he J
    · rw [suf, suf, next J]
      congr 1
      simp only [charge, finish, show j = J.val from rfl, get J, entry_eq i hw J]
      rfl
    · intro k hk
      let K : Idx i := ⟨k, List.mem_range.mp hk⟩
      intro hne
      unfold finish
      change (row c J).1 = (row c K).1 → 0 < (entry i J).1 → 0 < (entry i K).1 →
        (row c J).2.1 + (entry i J).1 ≤ (row c K).2.1 ∨
        (row c K).2.1 + (entry i K).1 ≤ (row c J).2.1
      simpa only [get J, get K] using hd J K (fun h => hne (congrArg Fin.val h))
  · intro r h
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
    have hM := hw.1.1.2.2.2
    have h₁ := List.get_mem (l := jobs i) j
    have h₂ := List.get_mem (l := (jobs i).get j) (e j).2
    exact ⟨(hM _ h₁ _ h₂ _ (hs.1 (e j))).2, hb (e j), bound _⟩

private theorem decodedMember {A : Type} [BitstringEncoding A] {x : Bits} {l : List A}
    (hx : bitDecode x = some l) {a : A} (ha : a ∈ l) :
    ∃ b : Bits, bitDecode b = some a ∧ b.length ≤ x.length := by
  obtain ⟨bs, rfl, h⟩ := frames_of_decode hx
  clear hx
  induction h with
  | nil => simp at ha
  | @cons b v bs l h _ ih =>
    simp only [List.mem_cons] at ha
    simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit]
    rcases ha with rfl | ha
    · exact ⟨b, h, by omega⟩
    · obtain ⟨q, hq, hlen⟩ := ih ha
      exact ⟨q, hq, by omega⟩

private theorem short {x : Bits} {i : Inst} (hx : bitDecode x = some i) {c : List Row}
    (h : Accepts i c) (hr : ∀ r ∈ c,
      r.1 ≤ i.1.1 ∧ r.2.1 ≤ (∑ j : Idx i, (entry i j).1) ∧ r.2.2 ≤ i.1.2.2) :
    (bitEncode c).length ≤ x.length * (14 * x.length + 19) := by
  obtain ⟨hi, -⟩ := decode_pair_fields hx
  obtain ⟨hm, ht⟩ := decode_pair_fields hi
  obtain ⟨hj, hK⟩ := decode_pair_fields ht
  have sublength₁ (s : Bits) : (firstFrame s).length ≤ s.length := by
    have := length_frames s
    omega
  have hi' := sublength₁ x
  have ht' := (length_afterFrame_le (firstFrame x)).trans hi'
  have hj' := (sublength₁ (afterFrame (firstFrame x))).trans ht'
  have hn := (decoded_list_length_le hj).trans hj'
  have hm' : i.1.1.size ≤ x.length + 1 := by
    rw [← Option.some.inj hm]
    exact (size_decodeNat_le _).trans (Nat.add_le_add_right
      ((sublength₁ (firstFrame x)).trans hi') 1)
  have hK' : i.1.2.2.size ≤ x.length + 1 := by
    rw [← Option.some.inj hK]
    exact (size_decodeNat_le _).trans (Nat.add_le_add_right
      ((length_afterFrame_le (afterFrame (firstFrame x))).trans ht') 1)
  let L := x.length + 1
  have hp (j : Idx i) : (entry i j).1 < 2 ^ L := by
    have hw := h.1
    let k := opEquiv i hw j
    have hjob := List.get_mem (l := jobs i) j
    obtain ⟨b, hb, hb'⟩ := decodedMember hj hjob
    obtain ⟨d, hd, hd'⟩ := decodedMember hb (List.get_mem (l := (jobs i).get j) k.2)
    have he := (decode_pair_fields hd).1
    rw [entry_eq i hw j]
    change (((jobs i).get j).get k.2).1 < 2 ^ L
    rw [← Nat.size_le, ← Option.some.inj he]
    exact (size_decodeNat_le _).trans
      (Nat.add_le_add_right ((sublength₁ d).trans (hd'.trans (hb'.trans hj'))) 1)
  have hs : (∑ j : Idx i, (entry i j).1) < 2 ^ (2 * L) := by
    have hsum : (∑ j : Idx i, (entry i j).1) ≤ (jobs i).length * 2 ^ L := by
      calc
        _ ≤ ∑ _ : Idx i, 2 ^ L := Finset.sum_le_sum fun j _ => (hp j).le
        _ = _ := by simp
    have hnum : (jobs i).length < 2 ^ L :=
      hn.trans_lt ((show x.length < L from Nat.lt_succ_self _).trans (Nat.lt_two_pow_self (n := L)))
    rw [two_mul, pow_add]
    exact hsum.trans_lt (Nat.mul_lt_mul_of_pos_right hnum (by positivity))
  have hrow (r : Row) (hrc : r ∈ c) : (bitEncode r).length ≤ 7 * x.length + 9 := by
    obtain ⟨ha, hs', hk⟩ := hr r hrc
    have ha' := (Nat.size_le_size ha).trans hm'
    have hss : r.2.1.size ≤ 2 * L := Nat.size_le.mpr (hs'.trans_lt hs)
    have hk' := (Nat.size_le_size hk).trans hK'
    change (delimit (encodeNat r.1) ++ (delimit (encodeNat r.2.1) ++
      encodeNat r.2.2)).length ≤ _
    simp only [List.length_append, length_delimit, length_encodeNat]
    dsimp [L] at hss
    omega
  calc
    _ ≤ c.length * (2 * (7 * x.length + 9) + 1) := length_encode_list_le _ c hrow
    _ = c.length * (14 * x.length + 19) := by congr 1; omega
    _ ≤ _ := Nat.mul_le_mul_right _ (h.2.1.le.trans hn)

end Helpers

/-- **`PMPM||Σw_iC_i` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem multipurposeParallelMachinesWeightedCompletion_mem_NP :
    multipurposeParallelMachinesWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨V, hV, hspec⟩ := verifier
  refine ⟨Polynomial.X * (Polynomial.C 14 * Polynomial.X + Polynomial.C 19), V, hV, fun x => ?_⟩
  cases hx : BitstringEncoding.bitDecode (α := Inst) x with
  | none => simp [multipurposeParallelMachinesWeightedCompletionDec, hx, hspec]
  | some i =>
    simp only [multipurposeParallelMachinesWeightedCompletionDec, hx, decide_eq_true_eq, hspec,
      Option.some.injEq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hb⟩ := complete hw hf
      exact ⟨BitstringEncoding.bitEncode c, by simpa using short hx hc hb, i, c, rfl,
        BitstringEncoding.bitDecode_bitEncode c, hc⟩
    · rintro ⟨w, -, j, c, rfl, _, hc⟩
      exact sound hc

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelMachinesWeightedCompletion
