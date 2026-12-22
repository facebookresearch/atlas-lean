/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DeadlockExposurePacketSwitchingDefs

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.Karp.SubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Algebra.Order.BigOperators.Group.List
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.Finset.Prod

/-!
# DEADLOCK EXPOSURE IN PACKET SWITCHING NETWORKS belongs to NP

`deadlockExposurePacketSwitching_mem_NP` uses a certificate of binary packet multiplicities.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DeadlockExposurePacketSwitching

open BitstringEncoding

section Helpers

open ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Bits := List Bool

private theorem polyId : IsPolyTime (id : Bits → Bits) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private def pack (p r : Bits) : Bits := delimit p ++ r

@[simp] private theorem first_pack (p r : Bits) : firstFrame (pack p r) = p :=
  firstFrame_delimit p r

@[simp] private theorem after_pack (p r : Bits) : afterFrame (pack p r) = r :=
  afterFrame_delimit p r

private def frames (ps : List Bits) : Bits := (ps.map delimit).flatten

@[simp] private theorem frames_cons (p : Bits) (ps : List Bits) :
    frames (p :: ps) = pack p (frames ps) := rfl

private theorem frames_ne_nil (p : Bits) (ps : List Bits) : frames (p :: ps) ≠ [] := by
  simp [pack, ← List.length_eq_zero_iff]

private def suffixMap {A B : Type} (f : A → List A → B) : List A → List B
  | [] => []
  | a :: as => f a as :: suffixMap f as

private def walkStep (f : Bits → Bits → Bits → Bits) (s : Bits) : Bits :=
  let c := firstFrame s
  let rem := firstFrame (afterFrame s)
  let out := afterFrame (afterFrame s)
  if rem.isEmpty then s else
    pack c (pack (afterFrame rem)
      (out ++ delimit (f c (firstFrame rem) (afterFrame rem))))

private def walkMap (f : Bits → Bits → Bits → Bits) (c xs : Bits) : Bits :=
  let s := pack c (pack xs [])
  afterFrame (afterFrame ((walkStep f)^[(bitEncode s).length + 1] s))

private theorem walkStep_iter (f : Bits → Bits → Bits → Bits) (c : Bits)
    (ps : List Bits) (out : Bits) {k : ℕ} (hk : ps.length ≤ k) :
    (walkStep f)^[k] (pack c (pack (frames ps) out)) =
      pack c (pack [] (out ++ frames (suffixMap (fun p r => f c p (frames r)) ps))) := by
  induction k generalizing ps out with
  | zero =>
    obtain rfl : ps = [] := by simpa using hk
    simp [frames, suffixMap]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases ps with
    | nil =>
      simpa [walkStep, frames, suffixMap] using
        ih [] out (by simp)
    | cons p ps =>
      have hrem : (pack p (frames ps)).isEmpty = false := by
        cases p <;> rfl
      simp only [walkStep, first_pack, after_pack, frames_cons, hrem, Bool.false_eq_true,
        ite_false]
      rw [ih ps (out ++ delimit (f c p (frames ps))) (by simpa using hk)]
      simp [suffixMap, pack, List.append_assoc]

private theorem walkMap_frames (f : Bits → Bits → Bits → Bits) (c : Bits) (ps : List Bits) :
    walkMap f c (frames ps) = frames (suffixMap (fun p r => f c p (frames r)) ps) := by
  unfold walkMap
  dsimp only
  rw [walkStep_iter]
  · simp
  · rw [length_bitEncode_bits]
    have h := length_le_length_flatten_delimit ps
    simp only [pack, List.length_append, length_delimit, List.length_nil]
    unfold frames
    omega

private theorem polyWalkMap {f : Bits → Bits → Bits → Bits}
    (hf : IsPolyTime fun s => f (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)))
    {k : ℕ} (hsize : ∀ c p r, (f c p r).length ≤ p.length + k) :
    IsPolyTime fun s => walkMap f (firstFrame s) (afterFrame s) := by
  have ha := polyAfterFrame
  have hb := polyFirstFrame
  have hr := ha.comp hb
  have ht := hr.comp ha
  have ho := ha.comp ha
  have hF := (polyPack hb (polyPack (hr.comp hb) ht)).comp hf
  simp only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] at hF
  have hs : IsPolyTime (walkStep f) :=
    polyIte (hr.comp polyIsEmpty) polyId
      (polyPack hb (polyPack ht (polyAppend ho (hF.comp polyDelimit))))
  have hi := hs.iterate (3 * (2 * k + 3)) fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have h₁ := length_frames s
    have h₂ := length_frames (afterFrame s)
    have h₃ := length_frames (firstFrame (afterFrame s))
    have h₄ := hsize (firstFrame s) (firstFrame (firstFrame (afterFrame s)))
      (afterFrame (firstFrame (afterFrame s)))
    simp only [walkStep]
    split
    · omega
    · simp only [pack, List.length_append, length_delimit]
      omega
  exact (polyPack hb (polyPack ha (polyConst []))).comp (hi.comp ho)

/-- A polynomial-time transformation of encodings that is correct also on noncanonical inputs. -/
private def PolyMap {A B : Type} [BitstringEncoding A] [BitstringEncoding B] (g : A → B) : Prop :=
  ∃ f : Bits → Bits, IsPolyTime f ∧
    ∀ s a, bitDecode s = some a → bitDecode (f s) = some (g a)

private theorem pmId {A : Type} [BitstringEncoding A] : PolyMap (id : A → A) :=
  ⟨id, polyId, fun _ _ h => h⟩

private theorem pmConst {A B : Type} [BitstringEncoding A] [BitstringEncoding B] (b : B) :
    PolyMap (fun _ : A => b) :=
  ⟨fun _ => bitEncode b, polyConst _, fun _ _ _ => bitDecode_bitEncode b⟩

private theorem pmComp {A B C : Type} [BitstringEncoding A] [BitstringEncoding B]
    [BitstringEncoding C] {f : A → B} {g : B → C} (hf : PolyMap f) (hg : PolyMap g) :
    PolyMap (fun a => g (f a)) := by
  obtain ⟨f, hfp, hfc⟩ := hf
  obtain ⟨g, hgp, hgc⟩ := hg
  exact ⟨fun s => g (f s), hfp.comp hgp, fun s a h => hgc _ _ (hfc s a h)⟩

private theorem decode_pack {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
    {p r : Bits} {a : A} {b : B} (hp : bitDecode p = some a) (hr : bitDecode r = some b) :
    bitDecode (pack p r) = some (a, b) := by
  change (match undelimit (delimit p ++ r) with
    | none => none
    | some (u, v) => match bitDecode (α := A) u, bitDecode (α := B) v with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  simp only [undelimit_delimit, hp, hr]

private theorem pmPair {A B C : Type} [BitstringEncoding A] [BitstringEncoding B]
    [BitstringEncoding C] {f : A → B} {g : A → C} (hf : PolyMap f) (hg : PolyMap g) :
    PolyMap (fun a => (f a, g a)) := by
  obtain ⟨f, hfp, hfc⟩ := hf
  obtain ⟨g, hgp, hgc⟩ := hg
  exact ⟨fun s => pack (f s) (g s), polyPack hfp hgp,
    fun s a h => decode_pack (hfc s a h) (hgc s a h)⟩

private theorem pmFst {A B : Type} [BitstringEncoding A] [BitstringEncoding B] :
    PolyMap (Prod.fst : A × B → A) :=
  ⟨firstFrame, polyFirstFrame, fun s ⟨_, _⟩ h => (decode_pair_fields (x := s) h).1⟩

private theorem pmSnd {A B : Type} [BitstringEncoding A] [BitstringEncoding B] :
    PolyMap (Prod.snd : A × B → B) :=
  ⟨afterFrame, polyAfterFrame, fun s ⟨_, _⟩ h => (decode_pair_fields (x := s) h).2⟩

private theorem pmFirst {A B C : Type} [BitstringEncoding A] [BitstringEncoding B]
    [BitstringEncoding C] {f : A → B × C} (hf : PolyMap f) :
    PolyMap (fun a => (f a).1) := pmComp hf pmFst

private theorem pmSecond {A B C : Type} [BitstringEncoding A] [BitstringEncoding B]
    [BitstringEncoding C] {f : A → B × C} (hf : PolyMap f) :
    PolyMap (fun a => (f a).2) := pmComp hf pmSnd

private theorem nat_value {s : Bits} {n : ℕ} (h : bitDecode s = some n) : decodeNat s = n :=
  Option.some.inj h

private theorem pmNatLt {A : Type} [BitstringEncoding A] {f g : A → ℕ}
    (hf : PolyMap f) (hg : PolyMap g) :
    PolyMap (fun a => decide (f a < g a)) := by
  obtain ⟨f, hfp, hfc⟩ := hf
  obtain ⟨g, hgp, hgc⟩ := hg
  refine ⟨fun s => [decide (decodeNat (f s) < decodeNat (g s))],
    (polyNatLt hfp hgp).comp isPolyTime_singleton, fun s a h => ?_⟩
  change some (decide (decodeNat (f s) < decodeNat (g s))) = _
  rw [nat_value (hfc s a h), nat_value (hgc s a h)]

private theorem pmNatEq {A : Type} [BitstringEncoding A] {f g : A → ℕ}
    (hf : PolyMap f) (hg : PolyMap g) :
    PolyMap (fun a => decide (f a = g a)) := by
  obtain ⟨f, hfp, hfc⟩ := hf
  obtain ⟨g, hgp, hgc⟩ := hg
  refine ⟨fun s => [decide (decodeNat (f s) = decodeNat (g s))],
    (polyNatEq hfp hgp).comp isPolyTime_singleton, fun s a h => ?_⟩
  change some (decide (decodeNat (f s) = decodeNat (g s))) = _
  rw [nat_value (hfc s a h), nat_value (hgc s a h)]

private theorem pmBool {A : Type} [BitstringEncoding A] {f g : A → Bool}
    (op : Bool → Bool → Bool) (hf : PolyMap f) (hg : PolyMap g) :
    PolyMap (fun a => op (f a) (g a)) := by
  obtain ⟨f, hfp, hfc⟩ := hf
  obtain ⟨g, hgp, hgc⟩ := hg
  refine ⟨fun s => [op ((f s).headD false) ((g s).headD false)],
    (IsPolyTime.combine op (polyHead hfp) (polyHead hgp)).comp isPolyTime_singleton,
    fun s a h => ?_⟩
  change some (op ((f s).headD false) ((g s).headD false)) = _
  rw [bool_eq_of_decode (hfc s a h), bool_eq_of_decode (hgc s a h)]
  rfl

private theorem pmAnd {A : Type} [BitstringEncoding A] {f g : A → Bool}
    (hf : PolyMap f) (hg : PolyMap g) :
    PolyMap (fun a => f a && g a) := pmBool Bool.and hf hg

private theorem pmOr {A : Type} [BitstringEncoding A] {f g : A → Bool}
    (hf : PolyMap f) (hg : PolyMap g) :
    PolyMap (fun a => f a || g a) := pmBool Bool.or hf hg

private theorem pmNot {A : Type} [BitstringEncoding A] {f : A → Bool}
    (hf : PolyMap f) : PolyMap (fun a => !f a) := pmBool (fun b _ => !b) hf hf

private theorem pmLe {A : Type} [BitstringEncoding A] {f g : A → ℕ}
    (hf : PolyMap f) (hg : PolyMap g) :
    PolyMap (fun a => decide (f a ≤ g a)) := by
  convert pmNot (pmNatLt hg hf) using 1
  funext a
  apply Bool.eq_iff_iff.mpr
  simp

private theorem decode_frames {A : Type} [BitstringEncoding A]
    {s : Bits} {as : List A} (h : bitDecode s = some as) :
    ∃ ps, s = frames ps ∧ List.Forall₂ (fun p a => bitDecode p = some a) ps as := by
  change (undelimitBlocks s).bind (List.mapM bitDecode) = _ at h
  obtain ⟨ps, hp, hpa⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨ps, blocks_decode_sound hp, List.mapM_eq_some_iff_forall₂.mp hpa⟩

private theorem decode_of_frames {A : Type} [BitstringEncoding A] {ps : List Bits} {as : List A}
    (h : List.Forall₂ (fun p a => bitDecode p = some a) ps as) :
    bitDecode (frames ps) = some as := by
  change (undelimitBlocks (frames ps)).bind (List.mapM bitDecode) = _
  rw [show undelimitBlocks (frames ps) = some ps from undelimitBlocks_flatten_delimit ps]
  exact List.mapM_eq_some_iff_forall₂.mpr h

private theorem pmTail {A : Type} [BitstringEncoding A] :
    PolyMap (List.tail : List A → List A) := by
  refine ⟨afterFrame, polyAfterFrame, fun s as hd => ?_⟩
  obtain ⟨ps, rfl, hp⟩ := decode_frames hd
  clear hd
  cases hp with
  | nil => rfl
  | cons _ ht =>
    simpa only [frames_cons, after_pack, List.tail_cons] using decode_of_frames ht

private theorem pmEmpty {A : Type} [BitstringEncoding A] :
    PolyMap (List.isEmpty : List A → Bool) := by
  refine ⟨fun s => [s.isEmpty], polyIsEmpty.comp isPolyTime_singleton, fun s as h => ?_⟩
  obtain ⟨ps, rfl, hp⟩ := decode_frames h
  cases hp with
  | nil => rfl
  | @cons b _ bs _ _ _ =>
    have he : (frames (b :: bs)).isEmpty = false := by
      cases b <;> rfl
    change some (frames (b :: bs)).isEmpty = some false
    rw [he]

private theorem pmLenEq {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
    {f : A → List B} {g : A → ℕ} (hf : PolyMap f) (hg : PolyMap g) :
    PolyMap (fun a => decide ((f a).length = g a)) := by
  obtain ⟨f, hfp, hfc⟩ := hf
  obtain ⟨g, hgp, hgc⟩ := hg
  refine ⟨fun s => [frameCountEq (g s) (f s)],
    (polyFrameCountEq hgp hfp).comp isPolyTime_singleton, fun s a h => ?_⟩
  dsimp only
  rw [frameCountEq_decode (hfc s a h), nat_value (hgc s a h)]
  rfl

private theorem pmIndexLt {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
    {f : A → ℕ} {g : A → List B} (hf : PolyMap f) (hg : PolyMap g) :
    PolyMap (fun a => decide (f a < (g a).length)) := by
  obtain ⟨f, hfp, hfc⟩ := hf
  obtain ⟨g, hgp, hgc⟩ := hg
  refine ⟨fun s => [frameLt (f s) (g s)],
    (polyFrameLt hfp hgp).comp isPolyTime_singleton, fun s a h => ?_⟩
  dsimp only
  rw [frameLt_decode (hgc s a h), nat_value (hfc s a h)]
  rfl

private theorem pmGet {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
    {f : A → List B} {g : A → ℕ} (hf : PolyMap f) (hg : PolyMap g) (d : B) :
    PolyMap (fun a => (f a).getD (g a) d) := by
  obtain ⟨fRaw, hfp, hfc⟩ := hf
  obtain ⟨gRaw, hgp, hgc⟩ := hg
  refine ⟨fun s => if frameLt (gRaw s) (fRaw s) then frameAt (gRaw s) (fRaw s) else bitEncode d,
    polyIte (polyFrameLt hgp hfp) (polyFrameAt hgp hfp) (polyConst _), fun s a h => ?_⟩
  dsimp only
  rw [frameLt_decode (hfc s a h)]
  have he := nat_value (hgc s a h)
  by_cases hi : g a < (f a).length
  · have hi' : decodeNat (gRaw s) < (f a).length := he.symm ▸ hi
    rw [ite_eq_left (decide_eq_true hi'), List.getD_eq_getElem _ _ hi]
    simpa only [he] using frameAt_decode (hfc s a h) hi'
  · have hi' : ¬ decodeNat (gRaw s) < (f a).length := he.symm ▸ hi
    rw [ite_eq_right (fun h => hi' (of_decide_eq_true h))]
    simp only [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none,
      bitDecode_bitEncode]

private theorem pmAll {A B C : Type} [BitstringEncoding A] [BitstringEncoding B]
    [BitstringEncoding C] {f : A → B} {g : A → List C} {p : B × C → Bool}
    (hf : PolyMap f) (hg : PolyMap g) (hp : PolyMap p) :
    PolyMap (fun a => (g a).all fun c => p (f a, c)) := by
  obtain ⟨f, hfp, hfc⟩ := hf
  obtain ⟨g, hgp, hgc⟩ := hg
  obtain ⟨p, hpp, hpc⟩ := hp
  let test (b c : Bits) := (p (pack b c)).headD false
  have ht : IsPolyTime fun s => test (firstFrame s) (afterFrame s) := by
    simpa only [test, pack, Function.comp_def] using
      polyHead ((polyPack polyFirstFrame polyAfterFrame).comp hpp)
  refine ⟨fun s => [allF test (f s) (g s)],
    (polyAllF ht hfp hgp).comp isPolyTime_singleton, fun s a h => ?_⟩
  dsimp only
  rw [allF_decode (hgc s a h)]
  · rfl
  · intro c v hc
    simp [test, bool_eq_of_decode (hpc _ _ (decode_pack (hfc s a h) hc))]

private theorem pmAny {A B C : Type} [BitstringEncoding A] [BitstringEncoding B]
    [BitstringEncoding C] {f : A → B} {g : A → List C} {p : B × C → Bool}
    (hf : PolyMap f) (hg : PolyMap g) (hp : PolyMap p) :
    PolyMap (fun a => (g a).any fun c => p (f a, c)) := by
  obtain ⟨f, hfp, hfc⟩ := hf
  obtain ⟨g, hgp, hgc⟩ := hg
  obtain ⟨p, hpp, hpc⟩ := hp
  let test (b c : Bits) := (p (pack b c)).headD false
  have ht : IsPolyTime fun s => test (firstFrame s) (afterFrame s) := by
    simpa only [test, pack, Function.comp_def] using
      polyHead ((polyPack polyFirstFrame polyAfterFrame).comp hpp)
  refine ⟨fun s => [anyF test (f s) (g s)],
    (polyAnyF ht hfp hgp).comp isPolyTime_singleton, fun s a h => ?_⟩
  dsimp only
  rw [anyF_decode (hgc s a h)]
  · rfl
  · intro c v hc
    simp [test, bool_eq_of_decode (hpc _ _ (decode_pack (hfc s a h) hc))]

private theorem pmAll₂ {A B C D : Type} [BitstringEncoding A] [BitstringEncoding B]
    [BitstringEncoding C] [BitstringEncoding D] {f : A → B} {g : A → List C} {j : A → List D}
    {p : B × C × D → Bool} (hf : PolyMap f) (hg : PolyMap g) (hj : PolyMap j)
    (hp : PolyMap p) :
    PolyMap (fun a => decide ((g a).length = (j a).length) &&
      ((g a).zip (j a)).all fun q => p (f a, q.1, q.2)) := by
  obtain ⟨fRaw, hfp, hfc⟩ := hf
  obtain ⟨g, hgp, hgc⟩ := hg
  obtain ⟨j, hjp, hjc⟩ := hj
  obtain ⟨pRaw, hpp, hpc⟩ := hp
  let test (b c d : Bits) := (pRaw (pack b (pack c d))).headD false
  have ht : IsPolyTime fun s =>
      test (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
    simpa only [test, pack, Function.comp_def] using
      polyHead ((polyPack polyFirstFrame
        (polyPack (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame))).comp
        hpp)
  refine ⟨fun s => [all2 test (fRaw s) (g s) (j s)],
    (polyAll2 ht hfp hgp hjp).comp isPolyTime_singleton, fun s a h => ?_⟩
  dsimp only
  rw [all2_decode (Q := fun u v => p (f a, u, v)) (hgc s a h) (hjc s a h)]
  · rfl
  · intro c d u v hc hd
    simp [test, bool_eq_of_decode (hpc _ _ (decode_pack (hfc s a h) (decode_pack hc hd)))]

private theorem pmSuffix {A B C D : Type} [BitstringEncoding A] [BitstringEncoding B]
    [BitstringEncoding C] [BitstringEncoding D] {f : A → B} {g : A → List C}
    {p : B × C × List C → D} (hf : PolyMap f) (hg : PolyMap g)
    (run : Bits → Bits → Bits → Bits)
    (hrun : IsPolyTime fun s => run (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)))
    {k : ℕ} (hlen : ∀ c v r, (run c v r).length ≤ v.length + k)
    (hc : ∀ c v r b u us, bitDecode c = some b → bitDecode v = some u →
      bitDecode r = some us → bitDecode (run c v r) = some (p (b, u, us))) :
    PolyMap (fun a => suffixMap (fun v r => p (f a, v, r)) (g a)) := by
  obtain ⟨fRaw, hfp, hfc⟩ := hf
  obtain ⟨gRaw, hgp, hgc⟩ := hg
  refine ⟨fun s => walkMap run (fRaw s) (gRaw s), ?_, fun s a h => ?_⟩
  · convert (polyPack hfp hgp).comp (polyWalkMap hrun hlen) using 1
    funext s
    simp
  · obtain ⟨ps, he, hp⟩ := decode_frames (hgc s a h)
    simp only at ⊢
    rw [he, walkMap_frames]
    clear he
    apply decode_of_frames
    have hb := hfc s a h
    generalize g a = zs at hp ⊢
    induction hp with
    | nil => exact .nil
    | cons hv hs ih =>
      exact .cons (hc _ _ _ _ _ _ hb hv (decode_of_frames hs)) ih

private theorem pmSuffixBool {A B C : Type} [BitstringEncoding A] [BitstringEncoding B]
    [BitstringEncoding C] {f : A → B} {g : A → List C} {p : B × C × List C → Bool}
    (hf : PolyMap f) (hg : PolyMap g) (hp : PolyMap p) :
    PolyMap (fun a => suffixMap (fun v r => p (f a, v, r)) (g a)) := by
  obtain ⟨run, hp, hc⟩ := hp
  refine pmSuffix hf hg (fun c v r => [(run (pack c (pack v r))).headD false]) ?_
    (k := 1) (fun _ _ _ => by simp) ?_
  · exact (polyHead ((polyPack polyFirstFrame (polyPack
      (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame))).comp hp)).comp
        isPolyTime_singleton
  · intro c v r b u us hb hu hs
    change some ((run (pack c (pack v r))).headD false) = _
    rw [bool_eq_of_decode (hc _ _ (decode_pack hb (decode_pack hu hs)))]
    rfl

private theorem pmSum : PolyMap (List.sum : List ℕ → ℕ) := by
  refine ⟨fun s => firstFrame (Partition.reduceToSubsetSum s),
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame,
    fun s as h => ?_⟩
  change bitDecode (firstFrame (Partition.reduceToSubsetSum s)) = _
  rw [Partition.reduceToSubsetSum, h]
  change bitDecode (firstFrame (delimit (encodeNat as.sum) ++ _)) = _
  rw [firstFrame_delimit]
  exact bitDecode_bitEncode as.sum

private theorem pmWeighted {A B C : Type} [BitstringEncoding A] [BitstringEncoding B]
    [BitstringEncoding C] {f : A → B} {g : A → List C} {p : B × C × List C → Bool}
    {w : C → ℕ} (hf : PolyMap f) (hg : PolyMap g) (hp : PolyMap p)
    (weight : Bits → Bits) (hw : IsPolyTime weight)
    (hlen : ∀ s, (weight s).length ≤ s.length)
    (hvalue : ∀ s a, bitDecode s = some a → bitDecode (weight s) = some (w a)) :
    PolyMap (fun a => (suffixMap (fun v r => if p (f a, v, r) then w v else 0) (g a)).sum) := by
  obtain ⟨run, hp, hc⟩ := hp
  let run' (c v r : Bits) := if (run (pack c (pack v r))).headD false then weight v else []
  have ht := polyHead ((polyPack polyFirstFrame (polyPack
    (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame))).comp hp)
  refine pmComp (B := List ℕ) (g := (List.sum : List ℕ → ℕ)) ?_ pmSum
  refine pmSuffix (D := ℕ) (p := fun x => if p x then w x.2.1 else 0) hf hg run'
    (polyIte ht ((polyAfterFrame.comp polyFirstFrame).comp hw) (polyConst []))
    (k := 0) (fun c v r => ?_) ?_
  · unfold run'
    split
    · simpa using hlen v
    · simp
  · intro c v r b u us hb hu hs
    change bitDecode (run' c v r) = some (if p (b, u, us) then w u else 0)
    unfold run'
    rw [bool_eq_of_decode (hc _ _ (decode_pack hb (decode_pack hu hs)))]
    cases p (b, u, us)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rfl
    · simp [hvalue v u hu]

private theorem pmTailOf {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
    {f : A → List B} (hf : PolyMap f) : PolyMap (fun a => (f a).tail) :=
  pmComp hf pmTail

private theorem pmEmptyOf {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
    {f : A → List B} (hf : PolyMap f) : PolyMap (fun a => (f a).isEmpty) :=
  pmComp hf pmEmpty

private theorem pmAllBool {A : Type} [BitstringEncoding A] {f : A → List Bool}
    (hf : PolyMap f) : PolyMap (fun a => (f a).all id) :=
  pmAll (pmConst false) hf pmSnd

private theorem pmEverySuffix {A B C : Type} [BitstringEncoding A] [BitstringEncoding B]
    [BitstringEncoding C] {f : A → B} {g : A → List C} {p : B × C × List C → Bool}
    (hf : PolyMap f) (hg : PolyMap g) (hp : PolyMap p) :
    PolyMap (fun a => (suffixMap (fun v r => p (f a, v, r)) (g a)).all id) :=
  pmAllBool (pmSuffixBool hf hg hp)

private def lastValue (xs : List ℕ) : ℕ :=
  (suffixMap (fun v r => if r.isEmpty then v else 0) xs).sum

private theorem lastValue_eq (xs : List ℕ) : lastValue xs = xs.getLastD 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => simp [lastValue, suffixMap]
    | cons b bs => simpa [lastValue, suffixMap] using ih

private theorem pmLast {A : Type} [BitstringEncoding A] {f : A → List ℕ}
    (hf : PolyMap f) : PolyMap (fun a => (f a).getLastD 0) := by
  simp_rw [← lastValue_eq]
  exact pmWeighted (pmConst false) hf (pmEmptyOf (pmSecond pmSnd)) id polyId
    (fun _ => le_rfl) (fun _ _ h => h)

private def natPairEq (a b : ℕ × ℕ) : Bool := decide (a.1 = b.1) && decide (a.2 = b.2)

private theorem pmNatPairEq {A : Type} [BitstringEncoding A] {f g : A → ℕ × ℕ}
    (hf : PolyMap f) (hg : PolyMap g) : PolyMap (fun a => natPairEq (f a) (g a)) :=
  pmAnd (pmNatEq (pmFirst hf) (pmFirst hg)) (pmNatEq (pmSecond hf) (pmSecond hg))

@[simp] private theorem natPairEq_true {a b : ℕ × ℕ} : natPairEq a b = true ↔ a = b := by
  simp [natPairEq, Prod.ext_iff]

private theorem list_eq_iff_zip {A : Type} [DecidableEq A] (a b : List A) :
    (decide (a.length = b.length) && (a.zip b).all fun q => decide (q.1 = q.2)) =
      decide (a = b) := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons a as ih =>
    cases b with
    | nil => rfl
    | cons b bs =>
      apply Bool.eq_iff_iff.mpr
      have h := Bool.eq_iff_iff.mp (ih bs)
      simp only [List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons, List.all_cons,
        Bool.and_eq_true, decide_eq_true_eq, List.cons.injEq] at h ⊢
      tauto

private theorem pmNatListEq {A : Type} [BitstringEncoding A] {f g : A → List ℕ}
    (hf : PolyMap f) (hg : PolyMap g) : PolyMap (fun a => decide (f a = g a)) := by
  simp_rw [← list_eq_iff_zip]
  exact pmAll₂ (pmConst false) hf hg (pmNatEq (pmFirst pmSnd) (pmSecond pmSnd))

private def nodupCheck {A} (eq : A → A → Bool) (xs : List A) : Bool :=
  (suffixMap (fun a t => !(t.any (eq a))) xs).all id

private theorem nodupCheck_spec {A} {eq : A → A → Bool} (h : ∀ a b, eq a b = true ↔ a = b)
    (xs : List A) : nodupCheck eq xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => simp [nodupCheck, suffixMap]
  | cons a as ih =>
    change (!as.any (eq a) && nodupCheck eq as) = true ↔ _
    simp only [Bool.and_eq_true, ih, List.nodup_cons, Bool.not_eq_true', Bool.eq_false_iff,
      ne_eq, List.any_eq_true, h]
    constructor
    · rintro ⟨hn, hd⟩
      exact ⟨fun hm => hn ⟨a, hm, rfl⟩, hd⟩
    · rintro ⟨hn, hd⟩
      exact ⟨fun ⟨_, hm, he⟩ => hn (he ▸ hm), hd⟩

private theorem pmNodup {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
    {eq : B → B → Bool} {f : A → List B} (hf : PolyMap f)
    (heq : PolyMap (fun p : B × B => eq p.1 p.2)) :
    PolyMap (fun a => nodupCheck eq (f a)) :=
  pmEverySuffix (pmConst false) hf (pmNot (pmAny (pmFirst pmSnd) (pmSecond pmSnd) heq))

private def chainCheck {A B} (adj : B → A → A → Bool) (c : B) (xs : List A) (d : A) : Bool :=
  (suffixMap (fun a t => t.isEmpty || adj c a (t.getD 0 d)) xs).all id

private theorem chainCheck_spec {A B} {adj : B → A → A → Bool}
    (c : B) (xs : List A) (d : A) :
    chainCheck adj c xs d = true ↔ xs.IsChain (fun a b => adj c a b = true) := by
  induction xs with
  | nil => simp [chainCheck, suffixMap]
  | cons a as ih =>
    change ((as.isEmpty || adj c a (as.getD 0 d)) && chainCheck adj c as d) = true ↔ _
    cases as <;> simp [List.isChain_cons_cons, ih]

private theorem pmChain {A B C : Type} [BitstringEncoding A] [BitstringEncoding B]
    [BitstringEncoding C] {adj : B → C → C → Bool} {f : A → B} {g : A → List C}
    (hf : PolyMap f) (hg : PolyMap g) (d : C)
    (ha : PolyMap (fun p : B × C × C => adj p.1 p.2.1 p.2.2)) :
    PolyMap (fun a => chainCheck adj (f a) (g a) d) :=
  pmEverySuffix hf hg (pmOr (pmEmptyOf (pmSecond pmSnd))
    (pmComp (pmPair pmFst (pmPair (pmFirst pmSnd) (pmGet (pmSecond pmSnd) (pmConst 0) d))) ha))

private abbrev Instance := DeadlockExposurePacketSwitchingInstance
private abbrev Edge := ℕ × ℕ
private abbrev Window := ℕ × ℕ × ℕ
private abbrev PacketCount := (ℕ × ℕ) × ℕ
private abbrev Certificate := List PacketCount

private def edges (i : Instance) : List Edge := i.2.1
private def caps (i : Instance) : List ℕ := i.2.2.1
private def routes (i : Instance) : List (List ℕ) := i.2.2.2.1
private def windows (i : Instance) : List Window := i.2.2.2.2
private def windowKey (w : Window) : Edge := (w.1, w.2.1)
private def routeKey (r : List ℕ) : Edge := (r.getD 0 0, r.getLastD 0)

private theorem pmRouteKey {A : Type} [BitstringEncoding A] {f : A → List ℕ}
    (hf : PolyMap f) : PolyMap (fun a => routeKey (f a)) :=
  pmPair (pmGet hf (pmConst 0) 0) (pmLast hf)

private theorem pmWindowKey {A : Type} [BitstringEncoding A] {f : A → Window}
    (hf : PolyMap f) : PolyMap (fun a => windowKey (f a)) :=
  pmPair (pmFirst hf) (pmFirst (pmSecond hf))

private def memberEdge (es : List Edge) (e : Edge) : Bool := es.any (natPairEq e)

private theorem pmMemberEdge {A : Type} [BitstringEncoding A]
    {f : A → List Edge} {g : A → Edge} (hf : PolyMap f) (hg : PolyMap g) :
    PolyMap (fun a => memberEdge (f a) (g a)) :=
  pmAny hg hf (pmNatPairEq pmFst pmSnd)

@[simp] private theorem memberEdge_true {es : List Edge} {e : Edge} :
    memberEdge es e = true ↔ e ∈ es := by
  simp only [memberEdge, List.any_eq_true, natPairEq_true]
  exact ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨e, h, rfl⟩⟩

private def adjacent (es : List Edge) (u v : ℕ) : Bool :=
  memberEdge es (u, v) || memberEdge es (v, u)

private theorem pmAdjacent :
    PolyMap (fun p : List Edge × ℕ × ℕ => adjacent p.1 p.2.1 p.2.2) :=
  pmOr (pmMemberEdge pmFst pmSnd)
    (pmMemberEdge pmFst (pmPair (pmSecond pmSnd) (pmFirst pmSnd)))

private def edgeCheck (i : Instance) (e : Edge) : Bool :=
  decide (e.1 < i.1) && decide (e.2 < i.1) && !decide (e.1 = e.2) &&
    !memberEdge (edges i) (e.2, e.1)

private theorem pmEdge :
    PolyMap (fun p : Instance × Edge => edgeCheck p.1 p.2) := by
  unfold edgeCheck edges
  exact pmAnd (pmAnd (pmAnd (pmNatLt (pmFirst pmSnd) (pmFirst pmFst))
    (pmNatLt (pmSecond pmSnd) (pmFirst pmFst))) (pmNot (pmNatEq (pmFirst pmSnd) (pmSecond pmSnd))))
    (pmNot (pmMemberEdge (pmFirst (pmSecond pmFst))
      (pmPair (pmSecond pmSnd) (pmFirst pmSnd))))

private def routeCheck (i : Instance) (r : List ℕ) : Bool :=
  !r.isEmpty && nodupCheck (fun a b : ℕ => decide (a = b)) r &&
    r.all (fun v => decide (v < i.1)) && chainCheck adjacent (edges i) r 0

private theorem pmRoute :
    PolyMap (fun p : Instance × List ℕ => routeCheck p.1 p.2) := by
  unfold routeCheck edges
  exact pmAnd (pmAnd (pmAnd (pmNot (pmEmptyOf pmSnd)) (pmNodup pmSnd (pmNatEq pmFst pmSnd)))
    (pmAll (pmFirst pmFst) pmSnd (pmNatLt pmSnd pmFst)))
    (pmChain (pmFirst (pmSecond pmFst)) pmSnd 0 pmAdjacent)

private def wellCheck (i : Instance) : Bool :=
  nodupCheck natPairEq (edges i) && (edges i).all (edgeCheck i) &&
    decide ((caps i).length = i.1) && (caps i).all (fun c => decide (0 < c)) &&
    nodupCheck (fun a b : List ℕ => decide (a = b)) (routes i) &&
    (routes i).all (routeCheck i) &&
    nodupCheck (fun a b => natPairEq (windowKey a) (windowKey b)) (windows i) &&
    (windows i).all (fun e => (routes i).any fun r => natPairEq (routeKey r) (windowKey e)) &&
    (routes i).all (fun r => (windows i).any fun e => natPairEq (windowKey e) (routeKey r))

private theorem pmWell : PolyMap wellCheck := by
  have he : PolyMap edges := pmFirst pmSnd
  have hc : PolyMap caps := pmFirst (pmSecond pmSnd)
  have hr : PolyMap routes := pmFirst (pmSecond (pmSecond pmSnd))
  have hw : PolyMap windows := pmSecond (pmSecond (pmSecond pmSnd))
  have hw₁ : PolyMap (fun a : Instance × Window =>
      (routes a.1).any fun r => natPairEq (routeKey r) (windowKey a.2)) :=
    pmAny (pmWindowKey pmSnd) (pmComp pmFst hr) (pmNatPairEq (pmRouteKey pmSnd) pmFst)
  have hw₂ : PolyMap (fun a : Instance × List ℕ =>
      (windows a.1).any fun e => natPairEq (windowKey e) (routeKey a.2)) :=
    pmAny (pmRouteKey pmSnd) (pmComp pmFst hw) (pmNatPairEq (pmWindowKey pmSnd) pmFst)
  unfold wellCheck
  exact pmAnd (pmAnd (pmAnd (pmAnd (pmAnd (pmAnd (pmAnd (pmAnd
    (pmNodup he (pmNatPairEq pmFst pmSnd)) (pmAll pmId he pmEdge))
    (pmLenEq hc pmFst)) (pmAll (pmConst false) hc (pmNatLt (pmConst 0) pmSnd)))
    (pmNodup hr (pmNatListEq pmFst pmSnd))) (pmAll pmId hr pmRoute))
    (pmNodup hw (pmNatPairEq (pmWindowKey pmFst) (pmWindowKey pmSnd)))) (pmAll pmId hw hw₁))
    (pmAll pmId hr hw₂)

private def windowSum (i : Instance) (key : Edge) : ℕ :=
  (suffixMap (fun w _ => if natPairEq (windowKey w) key then w.2.2 else 0) (windows i)).sum

private theorem pmWindowSum {A : Type} [BitstringEncoding A] {f : A → Instance} {g : A → Edge}
    (hf : PolyMap f) (hg : PolyMap g) : PolyMap (fun a => windowSum (f a) (g a)) := by
  exact pmWeighted hg (pmSecond (pmSecond (pmSecond (pmSecond hf))))
    (pmNatPairEq (pmWindowKey (pmFirst pmSnd)) pmFst)
    (fun s => afterFrame (afterFrame s)) (polyAfterFrame.comp polyAfterFrame)
    (fun s => (length_afterFrame_le _).trans (length_afterFrame_le s))
    (fun _ ⟨_, _, _⟩ h => (decode_pair_fields (decode_pair_fields h).2).2)

private def countWhere {C : Type} (p : C → ℕ × ℕ → Bool) (c : C) (ps : Certificate) : ℕ :=
  (suffixMap (fun q _ => if p c q.1 then q.2 else 0) ps).sum

private theorem pmCountWhere {A C : Type} [BitstringEncoding A] [BitstringEncoding C]
    {p : C → (ℕ × ℕ) → Bool} {f : A → C} {g : A → Certificate}
    (hf : PolyMap f) (hg : PolyMap g) (hp : PolyMap (fun a : C × (ℕ × ℕ) => p a.1 a.2)) :
    PolyMap (fun a => countWhere p (f a) (g a)) :=
  pmWeighted hf hg (pmComp (pmPair pmFst (pmFirst (pmFirst pmSnd))) hp)
    afterFrame polyAfterFrame length_afterFrame_le
    (fun s ⟨_, _⟩ h => (decode_pair_fields (x := s) h).2)

private theorem pmRouteAt {A : Type} [BitstringEncoding A] {f : A → Instance} {g : A → ℕ}
    (hf : PolyMap f) (hg : PolyMap g) : PolyMap (fun a => route (f a) (g a)) :=
  pmGet (pmFirst (pmSecond (pmSecond (pmSecond hf)))) hg []

private theorem pmLocation {A : Type} [BitstringEncoding A] {f : A → Instance}
    {g : A → ℕ × ℕ} (hf : PolyMap f) (hg : PolyMap g) :
    PolyMap (fun a => location (f a) (g a)) :=
  pmGet (pmRouteAt hf (pmFirst hg)) (pmSecond hg) 0

private theorem pmBuffers {A : Type} [BitstringEncoding A] {f : A → Instance} {g : A → ℕ}
    (hf : PolyMap f) (hg : PolyMap g) : PolyMap (fun a => buffers (f a) (g a)) :=
  pmGet (pmFirst (pmSecond (pmSecond hf))) hg 0

private def atVertex (c : Instance × ℕ) (q : ℕ × ℕ) : Bool :=
  decide (location c.1 q = c.2)

private def onWindow (c : Instance × Edge) (q : ℕ × ℕ) : Bool :=
  natPairEq (routeKey (route c.1 q.1)) c.2

private def occupied (i : Instance) (ps : Certificate) (v : ℕ) : ℕ :=
  countWhere atVertex (i, v) ps

private def travelling (i : Instance) (ps : Certificate) (key : Edge) : ℕ :=
  countWhere onWindow (i, key) ps

private theorem pmOccupied {A : Type} [BitstringEncoding A]
    {f : A → Instance} {g : A → Certificate} {v : A → ℕ}
    (hf : PolyMap f) (hg : PolyMap g) (hv : PolyMap v) :
    PolyMap (fun a => occupied (f a) (g a) (v a)) :=
  pmCountWhere (pmPair hf hv) hg
    (pmNatEq (pmLocation (pmFirst pmFst) pmSnd) (pmSecond pmFst))

private theorem pmTravelling {A : Type} [BitstringEncoding A]
    {f : A → Instance} {g : A → Certificate} {v : A → Edge}
    (hf : PolyMap f) (hg : PolyMap g) (hv : PolyMap v) :
    PolyMap (fun a => travelling (f a) (g a) (v a)) :=
  pmCountWhere (pmPair hf hv) hg
    (pmNatPairEq (pmRouteKey (pmRouteAt (pmFirst pmFst) (pmFirst pmSnd))) (pmSecond pmFst))

private def nextVertex (i : Instance) (q : ℕ × ℕ) : ℕ :=
  (route i q.1).tail.getD q.2 0

private def packetCheck (i : Instance) (ps : Certificate) (pc : PacketCount) : Bool :=
  decide (0 < pc.2) && decide (pc.1.1 < (routes i).length) &&
    decide (pc.1.2 < (route i pc.1.1).tail.length) &&
    decide (occupied i ps (location i pc.1) ≤ buffers i (location i pc.1)) &&
    decide (buffers i (nextVertex i pc.1) ≤ occupied i ps (nextVertex i pc.1))

private theorem pmPacket :
    PolyMap (fun a : (Instance × Certificate) × PacketCount => packetCheck a.1.1 a.1.2 a.2) := by
  have hi : PolyMap (fun a : (Instance × Certificate) × PacketCount => a.1.1) := pmFirst pmFst
  have hp : PolyMap (fun a : (Instance × Certificate) × PacketCount => a.1.2) := pmSecond pmFst
  have hq := pmFirst (pmSnd (A := Instance × Certificate) (B := PacketCount))
  have hl := pmLocation hi hq
  have hn : PolyMap (fun a : (Instance × Certificate) × PacketCount => nextVertex a.1.1 a.2.1) :=
    pmGet (pmTailOf (pmRouteAt hi (pmFirst hq))) (pmSecond hq) 0
  unfold packetCheck routes
  exact pmAnd (pmAnd (pmAnd (pmAnd (pmNatLt (pmConst 0) (pmSecond pmSnd))
    (pmIndexLt (pmFirst hq) (pmFirst (pmSecond (pmSecond (pmSecond hi))))))
    (pmIndexLt (pmSecond hq) (pmTailOf (pmRouteAt hi (pmFirst hq)))))
    (pmLe (pmOccupied hi hp hl) (pmBuffers hi hl))) (pmLe (pmBuffers hi hn) (pmOccupied hi hp hn))

private def routeStateCheck (i : Instance) (ps : Certificate) (r : List ℕ) : Bool :=
  let key := routeKey r
  let t := travelling i ps key
  let w := windowSum i key
  decide (t ≤ w) && (decide (w ≤ t) || decide (buffers i key.1 ≤ occupied i ps key.1))

private theorem pmRouteState :
    PolyMap (fun a : (Instance × Certificate) × List ℕ => routeStateCheck a.1.1 a.1.2 a.2) := by
  have hi : PolyMap (fun a : (Instance × Certificate) × List ℕ => a.1.1) := pmFirst pmFst
  have hp : PolyMap (fun a : (Instance × Certificate) × List ℕ => a.1.2) := pmSecond pmFst
  have hk := pmRouteKey (pmSnd (A := Instance × Certificate))
  have ht := pmTravelling hi hp hk
  have hw := pmWindowSum hi hk
  exact pmAnd (pmLe ht hw)
    (pmOr (pmLe hw ht) (pmLe (pmBuffers hi (pmFirst hk)) (pmOccupied hi hp (pmFirst hk))))

private def check (a : Instance × Certificate) : Bool :=
  wellCheck a.1 && a.2.all (packetCheck a.1 a.2) && (routes a.1).all (routeStateCheck a.1 a.2)

private theorem pmCheck : PolyMap check :=
  pmAnd (pmAnd (pmComp pmFst pmWell) (pmAll pmId pmSnd pmPacket))
    (pmAll pmId (pmFirst (pmSecond (pmSecond (pmSecond pmFst)))) pmRouteState)

private theorem getD_zero_eq_headD (r : List ℕ) : r.getD 0 0 = r.headD 0 := by
  cases r <;> rfl

private theorem getD_tail (r : List ℕ) (k : ℕ) : r.tail.getD k 0 = r.getD (k + 1) 0 := by
  cases r <;> rfl

private theorem route_at (i : Instance) {j : ℕ} (hj : j < (routes i).length) :
    route i j = (routes i)[j] := List.getD_eq_getElem _ _ hj

private theorem route_mem (i : Instance) {j : ℕ} (hj : j < (routes i).length) :
    route i j ∈ routes i := by
  rw [route_at i hj]
  exact List.getElem_mem _

private theorem forall_routes (i : Instance) (p : List ℕ → Prop) :
    (∀ r ∈ routes i, p r) ↔ ∀ j < (routes i).length, p (route i j) := by
  constructor
  · exact fun h j hj => h _ (route_mem i hj)
  · intro h r hr
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hr
    rw [← he, ← route_at i hj]
    exact h j hj

private theorem exists_routes (i : Instance) (p : List ℕ → Prop) :
    (∃ r ∈ routes i, p r) ↔ ∃ j < (routes i).length, p (route i j) := by
  constructor
  · rintro ⟨r, hr, hp⟩
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hr
    exact ⟨j, hj, by rwa [route_at i hj, he]⟩
  · rintro ⟨j, hj, hp⟩
    exact ⟨_, route_mem i hj, hp⟩

private theorem window_nodup (ws : List Window) :
    nodupCheck (fun a b => natPairEq (windowKey a) (windowKey b)) ws = true ↔
      (ws.map windowKey).Nodup := by
  induction ws with
  | nil => simp [nodupCheck, suffixMap]
  | cons w ws ih =>
    change (!ws.any (fun a => natPairEq (windowKey w) (windowKey a)) &&
      nodupCheck (fun a b => natPairEq (windowKey a) (windowKey b)) ws) = true ↔ _
    simp only [Bool.and_eq_true, ih, List.map_cons, List.nodup_cons, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq, List.any_eq_true, natPairEq_true, List.mem_map]
    constructor
    · rintro ⟨hn, hd⟩
      exact ⟨fun ⟨a, ha, he⟩ => hn ⟨a, ha, he.symm⟩, hd⟩
    · rintro ⟨hn, hd⟩
      exact ⟨fun ⟨a, ha, he⟩ => hn ⟨a, ha, he.symm⟩, hd⟩

private theorem edgeCheck_true (i : Instance) (e : Edge) :
    edgeCheck i e = true ↔
      e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ edges i := by
  simp only [edgeCheck, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Bool.eq_false_iff, memberEdge_true, ne_eq]
  tauto

private theorem routeCheck_true (i : Instance) (r : List ℕ) :
    routeCheck i r = true ↔
      r ≠ [] ∧ r.Nodup ∧ (∀ v ∈ r, v < i.1) ∧
        r.IsChain (fun u v => (u, v) ∈ edges i ∨ (v, u) ∈ edges i) := by
  simp only [routeCheck, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    List.isEmpty_iff, List.all_eq_true, decide_eq_true_eq,
    nodupCheck_spec (fun a b : ℕ => decide_eq_true_iff), chainCheck_spec, adjacent,
    Bool.or_eq_true, memberEdge_true, ne_eq]
  tauto

private theorem wellCheck_true (i : Instance) : wellCheck i = true ↔ WellFormed i := by
  simp only [wellCheck, WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, nodupCheck_spec (fun _ _ => natPairEq_true),
    nodupCheck_spec (fun a b : List ℕ => decide_eq_true_iff), window_nodup,
    edgeCheck_true, routeCheck_true, natPairEq_true]
  rw [show (∀ e ∈ windows i, ∃ r ∈ routes i, routeKey r = windowKey e) ↔
      (∀ e ∈ windows i, ∃ j < (routes i).length,
          source i j = e.1 ∧ dest i j = e.2.1) by
    simp only [exists_routes, routeKey, windowKey, Prod.mk.injEq, getD_zero_eq_headD,
      source, dest]]
  rw [forall_routes i (fun r => ∃ e ∈ windows i, windowKey e = routeKey r)]
  simp only [routeKey, windowKey, Prod.mk.injEq, getD_zero_eq_headD, source, dest]
  unfold edges caps routes windows windowKey
  tauto

private theorem suffixMap_eq_map {A B : Type} (f : A → B) (xs : List A) :
    suffixMap (fun a _ => f a) xs = xs.map f := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [suffixMap, ih]

private theorem windowSum_aux (key : Edge) (ws : List Window) (h : (ws.map windowKey).Nodup) :
    (ws.map fun w => if natPairEq (windowKey w) key then w.2.2 else 0).sum =
      ((ws.find? fun e => e.1 = key.1 ∧ e.2.1 = key.2).map fun e => e.2.2).getD 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hn := List.nodup_cons.mp h
    by_cases he : windowKey w = key
    · have hw : ∀ a ∈ ws, natPairEq (windowKey a) key = false := by
        intro a ha
        apply Bool.eq_false_iff.mpr
        intro e
        exact hn.1 ((natPairEq_true.mp e).trans he.symm ▸ List.mem_map_of_mem ha)
      have hs : (ws.map fun a => if natPairEq (windowKey a) key then a.2.2 else 0).sum = 0 := by
        apply List.sum_eq_zero
        intro n hn
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hn
        simp [hw a ha]
      have he' : w.1 = key.1 ∧ w.2.1 = key.2 :=
        ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
      simp only [List.map_cons, List.sum_cons, natPairEq_true.mpr he, ite_true, hs,
        Nat.add_zero, List.find?_cons, decide_eq_true he', Option.map_some, Option.getD_some]
    · have he' : ¬ (w.1 = key.1 ∧ w.2.1 = key.2) := fun h => he (Prod.ext h.1 h.2)
      have hf : natPairEq (windowKey w) key ≠ true := fun h => he (natPairEq_true.mp h)
      simpa only [List.map_cons, List.sum_cons, hf, Bool.false_eq_true, ite_false,
        Nat.zero_add, List.find?_cons, decide_eq_false he'] using ih hn.2

private theorem windowSum_eq (i : Instance) (hw : WellFormed i) (key : Edge) :
    windowSum i key = window i key.1 key.2 := by
  rw [windowSum, suffixMap_eq_map]
  exact windowSum_aux key (windows i) hw.2.2.2.2.2.1

private def expand (ps : Certificate) : List (ℕ × ℕ) :=
  ps.flatMap fun q => List.replicate q.2 q.1

private theorem mem_expand {ps : Certificate} {q : ℕ × ℕ} :
    q ∈ expand ps ↔ ∃ pc ∈ ps, pc.1 = q ∧ 0 < pc.2 := by
  simp [expand, List.mem_flatMap, List.mem_replicate, Nat.pos_iff_ne_zero, eq_comm, and_comm]

private theorem countWhere_eq {C : Type} (p : C → (ℕ × ℕ) → Bool) (c : C) (ps : Certificate) :
    countWhere p c ps = (expand ps).countP (p c) := by
  induction ps with
  | nil => rfl
  | cons q ps ih =>
    change (if p c q.1 then q.2 else 0) + countWhere p c ps =
      (List.replicate q.2 q.1 ++ expand ps).countP (p c)
    simp [List.countP_append, List.countP_replicate, ih]

private theorem occupied_eq (i : Instance) (ps : Certificate) (v : ℕ) :
    occupied i ps v = occupancy i (expand ps) v := countWhere_eq _ _ _

private theorem travelling_eq (i : Instance) (ps : Certificate) (u v : ℕ) :
    travelling i ps (u, v) = inTransit i (expand ps) u v := by
  unfold travelling inTransit
  rw [countWhere_eq]
  congr 1
  funext q
  apply Bool.eq_iff_iff.mpr
  simp only [onWindow, routeKey, natPairEq, getD_zero_eq_headD, source, dest,
    Bool.and_eq_true, decide_eq_true_eq]
  exact decide_eq_true_iff.symm

private theorem no_occupants {i : Instance} {ps : Certificate} {v : ℕ}
    (h : ∀ q ∈ expand ps, location i q ≠ v) : occupied i ps v = 0 := by
  rw [occupied_eq]
  unfold occupancy
  exact List.countP_eq_zero.mpr (by simpa using h)

private theorem packetCheck_true (i : Instance) (ps : Certificate) (pc : PacketCount) :
    packetCheck i ps pc = true ↔
      0 < pc.2 ∧ pc.1.1 < (routes i).length ∧ pc.1.2 + 1 < (route i pc.1.1).length ∧
      occupancy i (expand ps) (location i pc.1) ≤ buffers i (location i pc.1) ∧
      buffers i ((route i pc.1.1).getD (pc.1.2 + 1) 0) ≤
        occupancy i (expand ps) ((route i pc.1.1).getD (pc.1.2 + 1) 0) := by
  simp only [packetCheck, Bool.and_eq_true, decide_eq_true_eq, occupied_eq, nextVertex,
    getD_tail, List.length_tail]
  omega

private theorem routeStateCheck_true (i : Instance) (hw : WellFormed i)
    (ps : Certificate) (r : List ℕ) :
    routeStateCheck i ps r = true ↔
      inTransit i (expand ps) (r.headD 0) (r.getLastD 0) ≤
        window i (r.headD 0) (r.getLastD 0) ∧
      (window i (r.headD 0) (r.getLastD 0) ≤
        inTransit i (expand ps) (r.headD 0) (r.getLastD 0) ∨
        buffers i (r.headD 0) ≤ occupancy i (expand ps) (r.headD 0)) := by
  simp only [routeStateCheck, routeKey, windowSum_eq i hw, travelling_eq, occupied_eq,
    getD_zero_eq_headD, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]

private theorem valid_location {i : Instance} (hw : WellFormed i) {q : ℕ × ℕ}
    (hr : q.1 < (routes i).length) (hk : q.2 < (route i q.1).length) :
    location i q < i.1 := by
  have h := (hw.2.2.2.2.1 _ (route_mem i hr)).2.2.1
  unfold location
  rw [List.getD_eq_getElem _ _ hk]
  exact h _ (List.getElem_mem _)

private theorem check_true (i : Instance) (ps : Certificate) :
    check (i, ps) = true ↔
      WellFormed i ∧ (∀ pc ∈ ps, 0 < pc.2) ∧ IsDeadlockState i (expand ps) := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, wellCheck_true, packetCheck_true]
  constructor
  · rintro ⟨⟨hw, hpc⟩, hr⟩
    have ht := (forall_routes i _).mp (fun r h => (routeStateCheck_true i hw ps r).mp (hr r h))
    refine ⟨hw, fun q hq => (hpc q hq).1, ?_⟩
    refine ⟨?_, ?_, fun j hj => (ht j hj).1, fun j hj => (ht j hj).2, ?_, ?_⟩
    · intro q hq
      obtain ⟨pc, hp, rfl, _⟩ := mem_expand.mp hq
      have h := hpc pc hp
      exact ⟨h.2.1, by omega⟩
    · intro v _
      by_cases hv : ∃ q ∈ expand ps, location i q = v
      · obtain ⟨q, hq, rfl⟩ := hv
        obtain ⟨pc, hp, rfl, _⟩ := mem_expand.mp hq
        exact (hpc pc hp).2.2.2.1
      · have hz := no_occupants (ps := ps) (v := v) (i := i)
          (fun q hq e => hv ⟨q, hq, e⟩)
        rw [occupied_eq] at hz
        simp [hz]
    · intro q hq
      obtain ⟨pc, hp, rfl, _⟩ := mem_expand.mp hq
      have := (hpc pc hp).2.2.1
      omega
    · intro q hq
      obtain ⟨pc, hp, rfl, _⟩ := mem_expand.mp hq
      exact (hpc pc hp).2.2.2.2
  · rintro ⟨hw, hp, hd⟩
    refine ⟨⟨hw, ?_⟩, ?_⟩
    · intro pc hc
      have hpos := hp pc hc
      have hm := mem_expand.mpr ⟨pc, hc, rfl, hpos⟩
      obtain ⟨hr, hk⟩ := hd.1 _ hm
      have hnd := hd.2.2.2.2.1 _ hm
      exact ⟨hpos, hr, by omega, hd.2.1 _ (valid_location hw hr hk), hd.2.2.2.2.2 _ hm⟩
    · intro r hr
      apply (routeStateCheck_true i hw ps r).mpr
      obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hr
      rw [← he, ← route_at i hj]
      exact ⟨hd.2.2.1 j hj, hd.2.2.2.1 j hj⟩

private def compress (ps : List (ℕ × ℕ)) : Certificate :=
  ps.dedup.map fun q => (q, ps.count q)

private theorem sum_filter_map {A : Type} (p : A → Bool) (w : A → ℕ) (xs : List A) :
    (xs.map fun a => if p a then w a else 0).sum = ((xs.filter p).map w).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : p a <;> simp [h, ih]

private theorem expand_compress (ps : List (ℕ × ℕ)) : (expand (compress ps)).Perm ps := by
  apply List.perm_iff_count.mpr
  intro q
  rw [List.count_eq_countP (l := expand (compress ps)), List.count_eq_countP (l := ps),
    ← countWhere_eq (fun (q : ℕ × ℕ) v => v == q) q]
  simp only [countWhere, suffixMap_eq_map, compress, List.map_map]
  change (ps.dedup.map fun v => if v == q then ps.count v else 0).sum = _
  rw [sum_filter_map]
  exact List.sum_map_count_dedup_filter_eq_countP _ _

private theorem compress_pos (ps : List (ℕ × ℕ)) :
    ∀ pc ∈ compress ps, 0 < pc.2 := by
  intro pc hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact List.count_pos_iff.mpr (List.mem_dedup.mp hq)

private theorem deadlock_perm (i : Instance) {p q : List (ℕ × ℕ)} (h : p.Perm q) :
    IsDeadlockState i p ↔ IsDeadlockState i q := by
  simp only [IsDeadlockState, occupancy, inTransit, h.mem_iff, List.Perm.countP_eq _ h]

private theorem count_le_occupied (i : Instance) (p : List (ℕ × ℕ)) (q : ℕ × ℕ) :
    p.count q ≤ occupancy i p (location i q) := by
  rw [List.count_eq_countP]
  unfold occupancy
  induction p with
  | nil => rfl
  | cons a p ih =>
    by_cases he : a = q
    · simpa [he] using Nat.add_le_add_right ih 1
    · by_cases hl : location i a = location i q
      · exact (by simpa [he, hl] using Nat.le_succ_of_le ih)
      · simpa [he, hl] using ih

private theorem decoded_nat_size {p : Bits} {n : ℕ} (h : bitDecode p = some n) :
    n.size ≤ p.length + 1 := by
  rw [← nat_value h, ← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem input_bounds {x : Bits} {i : Instance} (h : bitDecode x = some i) :
    (routes i).length ≤ x.length ∧ (∀ r ∈ routes i, r.length ≤ x.length) ∧
      ∀ b ∈ caps i, b.size ≤ x.length + 1 := by
  obtain ⟨n, es, bs, rs, ws⟩ := i
  obtain ⟨np, r₁, rfl, _, h₁⟩ := decoded_pair_parts h
  obtain ⟨ep, r₂, rfl, _, h₂⟩ := decoded_pair_parts h₁
  obtain ⟨bp, r₃, rfl, hb, h₃⟩ := decoded_pair_parts h₂
  obtain ⟨rp, wp, rfl, hr, _⟩ := decoded_pair_parts h₃
  have hlength := decoded_list_length_le hr
  have hsum := sum_le_of_decode (List.length : List ℕ → ℕ)
    (fun _ _ h => decoded_list_length_le h) hr
  have hbsize := sum_le_of_decode (fun b : ℕ => b.size - 1) (fun _ _ h => by
    have := decoded_nat_size h
    omega) hb
  simp only [routes, caps, List.length_append, length_delimit]
  refine ⟨by omega, ?_, ?_⟩
  · intro r hm
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) hm)
    omega
  · intro b hm
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun b : ℕ => b.size - 1) hm)
    omega

private theorem encoding_length (ps : Certificate) (n : ℕ)
    (h : ∀ pc ∈ ps, pc.1.1.size ≤ n ∧ pc.1.2.size ≤ n ∧ pc.2.size ≤ n) :
    (bitEncode ps).length ≤ ps.length * (14 * n + 7) := by
  induction ps with
  | nil => exact Nat.zero_le _
  | cons pc ps ih =>
    obtain ⟨ha, hb, hc⟩ := h pc (by simp)
    have hps := ih (fun q hq => h q (by simp [hq]))
    change (delimit (delimit (bitEncode pc.1) ++ bitEncode pc.2) ++ bitEncode ps).length ≤ _
    simp only [List.length_append, List.length_cons, length_delimit,
      BinaryNatEncoding.bitEncode_pair_nat_length, BinaryNatEncoding.length_bitEncode,
      Nat.add_mul]
    omega

private theorem compress_bound {x : Bits} {i : Instance} (hx : bitDecode x = some i)
    (hw : WellFormed i) {ps : List (ℕ × ℕ)} (hd : IsDeadlockState i ps) :
    (bitEncode (compress ps)).length ≤ 21 * (x.length + 1) ^ 3 := by
  obtain ⟨hroute, hpositions, hcap⟩ := input_bounds hx
  have hindex : ∀ q ∈ ps, q.1 < x.length ∧ q.2 < x.length := by
    intro q hq
    obtain ⟨hr, hk⟩ := hd.1 q hq
    exact ⟨hr.trans_le hroute, hk.trans_le (hpositions _ (route_mem i hr))⟩
  have hcard : (compress ps).length ≤ x.length ^ 2 := by
    let s := Finset.range x.length ×ˢ Finset.range x.length
    have hs : ps.toFinset ⊆ s := by
      intro q hq
      simpa [s] using hindex q (List.mem_toFinset.mp hq)
    have h := Finset.card_le_card hs
    have he : ps.toFinset = ps.dedup.toFinset := by
      ext q
      simp
    rw [he, List.toFinset_card_of_nodup (List.nodup_dedup ps)] at h
    simpa [compress, s, pow_two] using h
  have henc := encoding_length (compress ps) (x.length + 1) (by
    intro pc hpc
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpc
    have hq' := List.mem_dedup.mp hq
    obtain ⟨h₁, h₂⟩ := hindex q hq'
    obtain ⟨hr, hk⟩ := hd.1 _ hq'
    have hl := valid_location hw hr hk
    have hb : buffers i (location i q) ∈ caps i := by
      have hi : location i q < (caps i).length := by
        rwa [show (caps i).length = i.1 from hw.2.1]
      change (caps i).getD (location i q) 0 ∈ caps i
      rw [List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem hi
    have hpow : ∀ m : ℕ, m < 2 ^ (m + 1) := fun m =>
      Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    refine ⟨(Nat.size_le_size h₁.le).trans (Nat.size_le.mpr (hpow _)),
      (Nat.size_le_size h₂.le).trans (Nat.size_le.mpr (hpow _)), ?_⟩
    exact (Nat.size_le_size ((count_le_occupied i ps q).trans (hd.2.1 _ hl))).trans (hcap _ hb))
  refine henc.trans ((Nat.mul_le_mul hcard (show 14 * (x.length + 1) + 7 ≤
    21 * (x.length + 1) by omega)).trans ?_)
  nlinarith

private def verify (q : Bits × Bits) : Bool :=
  match bitDecode (α := Instance) q.1, bitDecode (α := Certificate) q.2 with
  | some i, some cs => check (i, cs)
  | _, _ => false

private theorem polyVerify : IsPolyTime verify := by
  obtain ⟨run, hp, hc⟩ := pmCheck
  have hun : IsPolyTime unframeBits := polyBlocks _ _ _
  let x (s : Bits) := unframeBits (firstFrame s)
  let w (s : Bits) := unframeBits (afterFrame s)
  have hx : IsPolyTime x := polyFirstFrame.comp hun
  have hw : IsPolyTime w := polyAfterFrame.comp hun
  have hn := polyDecodable_nat
  have he := polyDecodable_prod hn hn
  have hi : PolyDecodable Instance :=
    polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list he)
      (polyDecodable_prod (polyDecodable_list hn)
        (polyDecodable_prod (polyDecodable_list (polyDecodable_list hn))
          (polyDecodable_list (polyDecodable_prod hn he)))))
  have hcs : PolyDecodable Certificate := polyDecodable_list (polyDecodable_prod he hn)
  have hv := IsPolyTime.combine Bool.and (hi x hx) (hcs w hw)
  have hrun := polyHead ((polyPack hx hw).comp hp)
  have hf := polyHead (polyConst [false])
  have ht := (polyIteB hv hrun hf).comp isPolyTime_singleton
  apply polyEncoded ht
  rintro ⟨a, b⟩
  have hxa : x (bitEncode (a, b)) = a := by
    change unframeBits (firstFrame (delimit (bitEncode a) ++ bitEncode b)) = a
    simp [unframeBits_encode]
  have hwb : w (bitEncode (a, b)) = b := by
    change unframeBits (afterFrame (delimit (bitEncode a) ++ bitEncode b)) = b
    simp [unframeBits_encode]
  simp only [Function.comp_def, hxa, hwb, verify]
  cases ha : bitDecode (α := Instance) a <;> cases hb : bitDecode (α := Certificate) b
  · rfl
  · rfl
  · rfl
  · rename_i i cs
    change [(run (pack a b)).headD false] = _
    rw [bool_eq_of_decode (hc _ _ (decode_pack ha hb))]
    rfl

end Helpers

/-- **DEADLOCK EXPOSURE IN PACKET SWITCHING NETWORKS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem deadlockExposurePacketSwitching_mem_NP :
    deadlockExposurePacketSwitchingDec ∈ Cslib.Complexity.NP
    := by
  classical
  refine ⟨21 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  constructor
  · intro hx
    unfold deadlockExposurePacketSwitchingDec at hx
    cases hi : bitDecode (α := Instance) x with
    | none => simp [hi] at hx
    | some i =>
      simp only [hi, decide_eq_true_eq] at hx
      obtain ⟨hw, ps, hd⟩ := hx
      refine ⟨bitEncode (compress ps), ?_, ?_⟩
      · simpa using compress_bound hi hw hd
      · simp only [verify, hi, bitDecode_bitEncode]
        exact (check_true i _).mpr ⟨hw, compress_pos ps,
          (deadlock_perm i (expand_compress ps)).mpr hd⟩
  · rintro ⟨w, _, hv⟩
    cases hi : bitDecode (α := Instance) x with
    | none => simp [verify, hi] at hv
    | some i =>
      cases hc : bitDecode (α := Certificate) w with
      | none => simp [verify, hi, hc] at hv
      | some cs =>
        have hv' : check (i, cs) = true := by simpa [verify, hi, hc] using hv
        obtain ⟨hw, _, hd⟩ := (check_true i cs).mp hv'
        simpa only [deadlockExposurePacketSwitchingDec, hi, decide_eq_true_eq] using
          (show WellFormed i ∧ DeadlockExposurePacketSwitchingFeasible i from
            ⟨hw, expand cs, hd⟩)

end MetaMathlibExt.Complexity.NPComplete.DeadlockExposurePacketSwitching
