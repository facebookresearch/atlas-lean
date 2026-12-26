/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HospitalsResidentsWithCouplesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.EqualCardinalityPartition
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Logics.Propositional.CookReckhowProperties
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Hospitals/residents with couples belongs to NP

The certificate lists one hospital index per resident in `residents` order, using the number
of hospitals for an unassigned resident. The verifier interprets it as a function, reading the
first occurrence of each resident. It checks the predicates in the problem definition directly.

`Val` and `Test` track polynomial-time computation on raw strings related to decoded environments.
This avoids assuming canonical encodings even inside nested preference lists. Besides the frame
loops for quantification we use a loop that can emit part of each entry, or stop early. This gives
filtering, first-occurrence indices and tests on successive suffixes of a list.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HospitalsResidentsWithCouples

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameMap
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity (isPolyTime_id)
open CardinalitySubsetSum (polyFramedLength)
open EqualCardinalityPartition (Bits frames)
open MaximumWeightConnectedSubgraph (frames_of_decode)
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)

/-! ### A loop over nonempty suffixes of a framed list -/

private def walk (stop : Bits → Bool) (emit : Bits → Bits) (c : Bits) : List Bits → Bits
  | [] => []
  | p :: ps =>
    let q := delimit c ++ frames (p :: ps)
    if stop q then [] else emit q ++ walk stop emit c ps

-- The first frame holds the context followed by the unread list; the rest is the output.
private def step (stop : Bits → Bool) (emit : Bits → Bits) (s : Bits) : Bits :=
  let q := firstFrame s
  if (afterFrame q).isEmpty || stop q then s
  else delimit (delimit (firstFrame q) ++ afterFrame (afterFrame q)) ++ (afterFrame s ++ emit q)

private theorem polyStep {stop : Bits → Bool} {emit : Bits → Bits}
    (hs : IsPolyTime stop) (he : IsPolyTime emit) : IsPolyTime (step stop emit) :=
  polyIte (combine Bool.or ((polyFirstFrame.comp polyAfterFrame).comp polyIsEmpty)
    (polyFirstFrame.comp hs)) isPolyTime_id
    (polyPack (polyPack (polyFirstFrame.comp polyFirstFrame)
      ((polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame))
      (polyAppend polyAfterFrame (polyFirstFrame.comp he)))

private theorem step_bound (stop : Bits → Bool) {emit : Bits → Bits}
    (hb : ∀ q, (emit q).length ≤ 2 * (firstFrame (afterFrame q)).length + 2) (s : Bits) :
    (step stop emit s).length ≤ s.length + 5 := by
  have := hb (firstFrame s)
  have h₁ := length_frames s
  have h₂ := length_frames (firstFrame s)
  have h₃ := length_frames (afterFrame (firstFrame s))
  simp only [step]
  split
  · omega
  · simp only [List.length_append, length_delimit]
    omega

private theorem run_walk (stop : Bits → Bool) (emit : Bits → Bits) (c : Bits)
    (k : ℕ) (ps : List Bits) (acc : Bits) (hk : ps.length ≤ k) :
    afterFrame ((step stop emit)^[k] (delimit (delimit c ++ frames ps) ++ acc)) =
      acc ++ walk stop emit c ps := by
  induction ps generalizing acc k with
  | nil =>
    have hf : step stop emit (delimit (delimit c ++ frames []) ++ acc) =
        delimit (delimit c ++ frames []) ++ acc := by
          simp only [step, firstFrame_delimit, afterFrame_delimit]
          rfl
    rw [Function.iterate_fixed hf, afterFrame_delimit, walk, List.append_nil]
  | cons p ps ih =>
    have hn : (frames (p :: ps)).isEmpty = false := by cases p <;> simp [frames, delimit]
    rw [walk]
    dsimp only
    split
    · rename_i h
      have hf : step stop emit (delimit (delimit c ++ frames (p :: ps)) ++ acc) =
          delimit (delimit c ++ frames (p :: ps)) ++ acc := by simp [step, h]
      rw [Function.iterate_fixed hf, afterFrame_delimit, List.append_nil]
    · rename_i h
      cases k with
      | zero => simp at hk
      | succ k =>
        have ht : afterFrame (frames (p :: ps)) = frames ps := by simp [frames]
        rw [Function.iterate_succ_apply]
        simp only [step, firstFrame_delimit, afterFrame_delimit, hn, Bool.false_or, h,
          Bool.false_eq_true, ite_false, ht]
        rw [ih k _ (by simpa using hk), List.append_assoc]

variable {Γ α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem polyWalk {stop : Bits → Bool} {emit xs : Bits → Bits}
    (hs : IsPolyTime stop) (he : IsPolyTime emit)
    (hb : ∀ q, (emit q).length ≤ 2 * (firstFrame (afterFrame q)).length + 2)
    (hx : IsPolyTime xs) :
    ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ c ps, frames ps = xs c → f c = walk stop emit c ps := by
  let init (c : Bits) := delimit (delimit c ++ xs c) ++ []
  have hi : IsPolyTime init := polyPack (polyPack isPolyTime_id hx) (polyConst [])
  have hit := IsPolyTime.iterate (polyStep hs he) 15 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := step_bound stop hb s
    omega)
  refine ⟨_, (hi.comp hit).comp polyAfterFrame, fun c ps h => ?_⟩
  have hl : ps.length ≤ (bitEncode (init c)).length + 1 := by
    have hh : undelimitBlocks (xs c) = some ps := by
      rw [← h]; exact undelimitBlocks_flatten_delimit _
    have := blocks_length_le hh
    rw [length_bitEncode_bits]
    simp only [init, List.length_append, length_delimit]
    omega
  simpa only [Function.comp_apply, init, h, List.nil_append] using
    run_walk stop emit c _ ps [] hl

private theorem polyLen : IsPolyTime (fun x : Bits => bitEncode x.length) := by
  convert polyFramedLength.comp polyFirstFrame using 1
  funext x
  simpa [BinaryNatEncoding.bitEncode_nat] using
    (firstFrame_delimit (encodeNat x.length) []).symm

/-! ### Computations on a decoded environment -/

-- `R s z` says that `s` represents the environment `z`. There can be many representations.
private def Val (R : Bits → Γ → Prop) (x : Γ → α) : Prop :=
  ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ s z, R s z → bitDecode (f s) = some (x z)

private def Test (R : Bits → Γ → Prop) (P : Γ → Prop) : Prop :=
  ∃ f : Bits → Bool, IsPolyTime f ∧ ∀ s z, R s z → (f s = true ↔ P z)

private def extend (R : Bits → Γ → Prop) (α : Type) [BitstringEncoding α]
    (s : Bits) (z : Γ × α) : Prop :=
  R (firstFrame s) z.1 ∧ bitDecode (afterFrame s) = some z.2

variable {R : Bits → Γ → Prop} {x y : Γ → α} {l : Γ → List α} {P Q : Γ → Prop}

private theorem Val.arg : Val (extend R α) Prod.snd :=
  ⟨_, polyAfterFrame, fun _ _ h => h.2⟩

private theorem Val.up (hx : Val R x) : Val (extend R β) (fun z => x z.1) := by
  obtain ⟨f, hf, he⟩ := hx
  exact ⟨_, polyFirstFrame.comp hf, fun _ _ h => he _ _ h.1⟩

private theorem Val.const (a : α) : Val R (fun _ => a) :=
  ⟨_, polyConst (bitEncode a), fun _ _ _ => bitDecode_bitEncode _⟩

private theorem Val.fst {a : Γ → α × β} (ha : Val R a) : Val R (fun z => (a z).1) := by
  obtain ⟨f, hf, he⟩ := ha
  exact ⟨_, hf.comp polyFirstFrame, fun s z h => (decode_pair_fields (he s z h)).1⟩

private theorem Val.snd {a : Γ → α × β} (ha : Val R a) : Val R (fun z => (a z).2) := by
  obtain ⟨f, hf, he⟩ := ha
  exact ⟨_, hf.comp polyAfterFrame, fun s z h => (decode_pair_fields (he s z h)).2⟩

private theorem Val.pair {b : Γ → β} (hx : Val R x) (hb : Val R b) :
    Val R (fun z => (x z, b z)) := by
  obtain ⟨f, hf, ef⟩ := hx
  obtain ⟨g, hg, eg⟩ := hb
  refine ⟨_, polyPack hf hg, fun s z h => ?_⟩
  simp [bitDecode_prod_eq, undelimit_delimit, ef s z h, eg s z h]

private theorem Test.congr (hp : Test R P) (e : ∀ z, P z ↔ Q z) : Test R Q := by
  obtain ⟨f, hf, he⟩ := hp
  exact ⟨f, hf, fun s z h => (he s z h).trans (e z)⟩

private theorem Test.and (hp : Test R P) (hq : Test R Q) : Test R (fun z => P z ∧ Q z) := by
  obtain ⟨f, hf, ef⟩ := hp
  obtain ⟨g, hg, eg⟩ := hq
  exact ⟨_, combine Bool.and hf hg, fun s z h => by simp [ef s z h, eg s z h]⟩

private theorem Test.or (hp : Test R P) (hq : Test R Q) : Test R (fun z => P z ∨ Q z) := by
  obtain ⟨f, hf, ef⟩ := hp
  obtain ⟨g, hg, eg⟩ := hq
  exact ⟨_, combine Bool.or hf hg, fun s z h => by simp [ef s z h, eg s z h]⟩

private theorem Test.neg (hp : Test R P) : Test R (fun z => ¬ P z) := by
  obtain ⟨f, hf, ef⟩ := hp
  exact ⟨_, polyNotB hf, fun s z h => by simp [← ef s z h]⟩

private theorem Test.all {p : Γ → α → Prop} (hl : Val R l)
    (hp : Test (extend R α) (fun z => p z.1 z.2)) : Test R (fun z => ∀ a ∈ l z, p z a) := by
  classical
  obtain ⟨f, hf, ef⟩ := hl
  obtain ⟨g, hg, eg⟩ := hp
  let pred (c b : Bits) := g (delimit c ++ b)
  have ht : IsPolyTime fun s => pred (firstFrame s) (afterFrame s) :=
    (polyPack polyFirstFrame polyAfterFrame).comp hg
  refine ⟨_, polyAllF ht isPolyTime_id hf, fun s z h => ?_⟩
  rw [allF_decode (Q := fun a => decide (p z a)) (ef s z h)]
  · simp
  · intro b a ha
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact eg (delimit s ++ b) (z, a) (by simp [extend, h, ha])

private theorem Test.any {p : Γ → α → Prop} (hl : Val R l)
    (hp : Test (extend R α) (fun z => p z.1 z.2)) : Test R (fun z => ∃ a ∈ l z, p z a) := by
  exact (Test.all (p := fun z a => ¬ p z a) hl hp.neg).neg.congr fun z => by simp

variable {m n : Γ → ℕ}

private theorem Val.lt (hm : Val R m) (hn : Val R n) : Test R (fun z => m z < n z) := by
  obtain ⟨f, hf, ef⟩ := hm
  obtain ⟨g, hg, eg⟩ := hn
  exact ⟨_, polyNatLt hf hg, fun s z h => by
    rw [decide_eq_true_eq, Option.some.inj (ef s z h), Option.some.inj (eg s z h)]⟩

private theorem Val.le (hm : Val R m) (hn : Val R n) : Test R (fun z => m z ≤ n z) :=
  (hn.lt hm).neg.congr fun _ => not_lt

private theorem Val.eq (hm : Val R m) (hn : Val R n) : Test R (fun z => m z = n z) := by
  obtain ⟨f, hf, ef⟩ := hm
  obtain ⟨g, hg, eg⟩ := hn
  exact ⟨_, polyNatEq hf hg, fun s z h => by
    rw [decide_eq_true_eq, Option.some.inj (ef s z h), Option.some.inj (eg s z h)]⟩

private theorem Val.getD (hl : Val R l) (hn : Val R n) (hx : Val R x) :
    Val R (fun z => (l z).getD (n z) (x z)) := by
  obtain ⟨f, hf, ef⟩ := hl
  obtain ⟨g, hg, eg⟩ := hn
  obtain ⟨d, hd, ed⟩ := hx
  refine ⟨_, polyIte (polyFrameLt hg hf) (polyFrameAt hg hf) hd, fun s z h => ?_⟩
  have e : decodeNat (g s) = n z := Option.some.inj (eg s z h)
  dsimp only
  rw [frameLt_decode (ef s z h), ← e]
  split
  · rename_i hh
    have hi := of_decide_eq_true hh
    rw [List.getD_eq_getElem _ _ hi]
    exact frameAt_decode (ef s z h) hi
  · rename_i hh
    rw [List.getD_eq_default _ _ (le_of_not_gt (mt decide_eq_true hh))]
    exact ed s z h

-- Add the one or two prospective residents in unary before comparing with a binary capacity.
private def countCode (k : ℕ) (s : Bits) :=
  bitEncode (frameMarks s ++ List.replicate k true).length

private theorem polyCountCode (k : ℕ) : IsPolyTime (countCode k) := by
  have hm : IsPolyTime frameMarks := polyScan _ _ _
  exact (polyAppend hm (polyConst (List.replicate k true))).comp polyLen

private theorem Val.lengthAdd (hl : Val R l) (k : ℕ) : Val R (fun z => (l z).length + k) := by
  obtain ⟨f, hf, ef⟩ := hl
  refine ⟨_, hf.comp (polyCountCode k), fun s z h => ?_⟩
  obtain ⟨ps, hp, hd⟩ := frames_of_decode (ef s z h)
  simp only [Function.comp_apply, countCode, hp, frameMarks_frames, hd.length_eq,
    List.length_append, List.length_replicate, bitDecode_bitEncode]

private theorem Val.len (hl : Val R l) : Val R (fun z => (l z).length) := hl.lengthAdd 0

/-! ### First occurrences, suffix tests and filtering -/

-- A nonempty framed list also represents the pair consisting of its head and its tail.
private theorem frames_decode {ps : List Bits} {as : List α}
    (h : List.Forall₂ (fun p a => bitDecode p = some a) ps as) :
    bitDecode (frames ps) = some as := by
  induction h with
  | nil => rfl
  | @cons p a ps as ha _ ih =>
    change bitDecode (delimit p ++ frames ps) = some (a :: as)
    rw [decode_list_delimit, ha, ih]
    rfl

private theorem suffixRep {s p : Bits} {z : Γ} {a : α} {ps : List Bits} {as : List α}
    (hs : R s z) (hp : bitDecode p = some a)
    (ht : List.Forall₂ (fun b x => bitDecode b = some x) ps as) :
    extend R (α × List α) (delimit s ++ frames (p :: ps)) (z, a, as) := by
  simp only [extend, firstFrame_delimit, afterFrame_delimit]
  refine ⟨hs, ?_⟩
  change bitDecode (delimit p ++ frames ps) = some (a, as)
  simp [bitDecode_prod_eq, undelimit_delimit, hp, frames_decode ht]

-- The walk emits one bit for each entry before the first successful suffix test.
private theorem Val.prefixLen (hl : Val R l) {p : Γ → α → List α → Prop}
    (hp : Test (extend R (α × List α)) (fun z => p z.1 z.2.1 z.2.2))
    (d : Γ → List α → ℕ) (h₀ : ∀ z, d z [] = 0)
    (h₁ : ∀ z a as, p z a as → d z (a :: as) = 0)
    (h₂ : ∀ z a as, ¬p z a as → d z (a :: as) = d z as + 1) :
    Val R (fun z => d z (l z)) := by
  obtain ⟨f, hf, ef⟩ := hl
  obtain ⟨g, hg, eg⟩ := hp
  obtain ⟨w, hw, ew⟩ := polyWalk hg (polyConst [true]) (by intro q; simp) hf
  refine ⟨_, hw.comp polyLen, fun s z h => ?_⟩
  obtain ⟨ps, he, hd⟩ := frames_of_decode (ef s z h)
  have aux {bs : List Bits} {as : List α}
      (ha : List.Forall₂ (fun b a => bitDecode b = some a) bs as) :
      (walk g (fun _ => [true]) s bs).length = d z as := by
    induction ha with
    | nil => simp [walk, h₀]
    | @cons b a bs as hb ht ih =>
      have e := eg _ _ (suffixRep h hb ht)
      rw [walk]
      dsimp only
      split
      · rename_i hpa
        rw [h₁ z a as (e.mp hpa)]; rfl
      · rename_i hpa
        simp [h₂ z a as (mt e.mpr hpa), ih]
  simp only [Function.comp_apply, ew s ps he.symm, aux hd, bitDecode_bitEncode]

-- Equality at the two entry types of preference lists compares decoded numbers.
private def EqTest (α : Type) [BitstringEncoding α] : Prop :=
  ∀ {Δ : Type} {S : Bits → Δ → Prop} {u v : Δ → α},
    Val S u → Val S v → Test S (fun z => u z = v z)

private theorem natEq : EqTest ℕ := fun hu hv => hu.eq hv

private theorem pairEq : EqTest (ℕ × ℕ) := by
  intro Δ S u v hu hv
  exact ((hu.fst.eq hv.fst).and (hu.snd.eq hv.snd)).congr fun _ => Prod.ext_iff.symm

private theorem Val.idx [DecidableEq α] (hl : Val R l) (hx : Val R x) (eq : EqTest α) :
    Val R (fun z => (l z).idxOf (x z)) := by
  refine hl.prefixLen (p := fun z a _ => a = x z) (eq Val.arg.fst hx.up)
    (fun z as => as.idxOf (x z)) (fun _ => rfl) ?_ ?_
  · exact fun _ _ _ h => List.idxOf_cons_eq _ h
  · exact fun _ _ _ h => List.idxOf_cons_ne _ h

private theorem Val.mem (hx : Val R x) (hl : Val R l) (eq : EqTest α) :
    Test R (fun z => x z ∈ l z) :=
  (Test.any (p := fun z a => a = x z) hl (eq Val.arg hx.up)).congr fun _ => by simp

-- A walk which writes a bit on every failing suffix tests all suffixes at once.
private theorem Val.suffix (hl : Val R l) {p : Γ → α → List α → Prop}
    (hp : Test (extend R (α × List α)) (fun z => p z.1 z.2.1 z.2.2))
    (q : Γ → List α → Prop) (h₀ : ∀ z, q z [])
    (h₁ : ∀ z a as, q z (a :: as) ↔ p z a as ∧ q z as) : Test R (fun z => q z (l z)) := by
  obtain ⟨f, hf, ef⟩ := hl
  obtain ⟨g, hg, eg⟩ := hp
  have hn : IsPolyTime (fun _ : Bits => false) := polyHead (polyConst [])
  let out (b : Bits) : Bits := if g b then [] else [true]
  have ho : IsPolyTime out := polyIte hg (polyConst []) (polyConst [true])
  obtain ⟨w, hw, ew⟩ := polyWalk hn ho (by intro b; unfold out; split <;> simp) hf
  refine ⟨_, hw.comp polyIsEmpty, fun s z h => ?_⟩
  obtain ⟨ps, he, hd⟩ := frames_of_decode (ef s z h)
  have aux {bs : List Bits} {as : List α}
      (ha : List.Forall₂ (fun b a => bitDecode b = some a) bs as) :
      walk (fun _ => false) out s bs = [] ↔ q z as := by
    induction ha with
    | nil => simp [walk, h₀]
    | @cons b a bs as hb ht ih =>
      have e := eg _ _ (suffixRep h hb ht)
      simp [walk, out, e, h₁, ← ih]
  simp only [Function.comp_apply, ew s ps he.symm, List.isEmpty_iff, aux hd]

private theorem Val.nodup (hl : Val R l) (eq : EqTest α) : Test R (fun z => (l z).Nodup) :=
  hl.suffix (p := fun _ a as => a ∉ as) (Val.arg.fst.mem Val.arg.snd eq).neg
    (fun _ as => as.Nodup) (fun _ => List.nodup_nil) (fun _ _ _ => List.nodup_cons)

private theorem Test.indices {p : Γ → ℕ → Prop} (hl : Val R l)
    (hp : Test (extend R ℕ) (fun z => p z.1 z.2)) :
    Test R (fun z => ∀ j < (l z).length, p z j) := by
  refine hl.suffix (p := fun z _ as => p z as.length) ?_
    (fun z as => ∀ j < as.length, p z j) (by simp) (fun _ _ _ => ?_)
  · obtain ⟨g, hg, eg⟩ := hp
    have hv : Val (extend R (α × List α)) (fun z => z.2.2.length) := Val.arg.snd.len
    obtain ⟨v, hv, ev⟩ := hv
    refine ⟨_, (polyPack polyFirstFrame hv).comp hg, fun s z h => ?_⟩
    exact eg (delimit (firstFrame s) ++ v s) (z.1, z.2.2.length)
      (by simp [extend, h.1, ev s z h])
  · rw [List.length_cons, Nat.forall_lt_succ_right, and_comm]

private theorem decode_append {a b : Bits} {as bs : List α}
    (ha : bitDecode a = some as) (hb : bitDecode b = some bs) :
    bitDecode (a ++ b) = some (as ++ bs) := by
  obtain ⟨ps, rfl, hp⟩ := frames_of_decode ha
  obtain ⟨qs, rfl, hq⟩ := frames_of_decode hb
  have e : frames ps ++ frames qs = frames (ps ++ qs) := by simp [frames]
  rw [e]
  apply frames_decode
  clear ha hb e
  induction hp with
  | nil => exact hq
  | cons ha _ ih => exact .cons ha ih

private theorem Val.append {k : Γ → List α} (hl : Val R l) (hk : Val R k) :
    Val R (fun z => l z ++ k z) := by
  obtain ⟨f, hf, ef⟩ := hl
  obtain ⟨g, hg, eg⟩ := hk
  exact ⟨_, polyAppend hf hg, fun s z h => decode_append (ef s z h) (eg s z h)⟩

private theorem Val.collect (hl : Val R l) {out : Bits → Bits} (ho : IsPolyTime out)
    (hb : ∀ q, (out q).length ≤ 2 * (firstFrame (afterFrame q)).length + 2)
    (d : Γ → List α → List β) (h₀ : ∀ z, d z [] = [])
    (h₁ : ∀ s z, R s z → ∀ b a, bitDecode b = some a → ∀ bs as,
      bitDecode bs = some as → ∀ t, bitDecode t = some (d z as) →
        bitDecode (out (delimit s ++ (delimit b ++ bs)) ++ t) = some (d z (a :: as))) :
    Val R (fun z => d z (l z)) := by
  obtain ⟨f, hf, ef⟩ := hl
  have hn : IsPolyTime (fun _ : Bits => false) := polyHead (polyConst [])
  obtain ⟨w, hw, ew⟩ := polyWalk hn ho hb hf
  refine ⟨w, hw, fun s z h => ?_⟩
  obtain ⟨ps, he, hd⟩ := frames_of_decode (ef s z h)
  rw [ew s ps he.symm]
  clear he
  dsimp only
  generalize l z = as at hd ⊢
  induction hd with
  | nil => rw [h₀]; rfl
  | cons ha ht ih => exact h₁ s z h _ _ ha _ _ (frames_decode ht) _ ih

private theorem Val.filter {p : Γ → α → Bool} (hl : Val R l)
    (hp : Test (extend R α) (fun z => p z.1 z.2 = true)) :
    Val R (fun z => (l z).filter (p z)) := by
  obtain ⟨g, hg, eg⟩ := hp
  let head (q : Bits) := firstFrame (afterFrame q)
  have hh : IsPolyTime head := polyAfterFrame.comp polyFirstFrame
  let out (q : Bits) := if g (delimit (firstFrame q) ++ head q) then delimit (head q) else []
  have ho : IsPolyTime out := polyIte ((polyPack polyFirstFrame hh).comp hg)
    (hh.comp polyDelimit) (polyConst [])
  refine hl.collect ho ?_ (fun z as => as.filter (p z)) (fun _ => rfl) ?_
  · intro q; unfold out head; split <;> simp [length_delimit]
  · intro s z h b a ha bs as _ t ht
    have e := eg (delimit s ++ b) (z, a) (by simp [extend, h, ha])
    simp only [out, head, firstFrame_delimit, afterFrame_delimit, e, List.filter_cons]
    split <;> simp [decode_list_delimit, ha, ht]

/-! ### The residents and their assignments -/

private abbrev Market := HospitalsResidentsWithCouplesInstance
private abbrev Couple := (ℕ × ℕ) × List (ℕ × ℕ)

-- The list of hospital indices is in resident order. An absent entry or an index outside
-- the market denotes an unassigned resident.
private def code (i : Market) (w : List ℕ) (r : ℕ) :=
  w.getD ((residents i).idxOf r) i.1.length

private def placement (i : Market) (w : List ℕ) (r : ℕ) : Option ℕ :=
  if code i w r < i.1.length then some (code i w r) else none

variable {i : Γ → Market} {w : Γ → List ℕ} {r h : Γ → ℕ}

private theorem Val.people (hi : Val R i) : Val R (fun z => residents (i z)) := by
  unfold residents
  apply Val.append
  · let out (q : Bits) := delimit (firstFrame (firstFrame (afterFrame q)))
    have ho : IsPolyTime out :=
      ((polyAfterFrame.comp polyFirstFrame).comp polyFirstFrame).comp polyDelimit
    refine hi.snd.fst.collect ho ?_ (fun _ as => as.map Prod.fst) (fun _ => rfl) ?_
    · intro q
      have := length_frames (firstFrame (afterFrame q))
      simp only [out, length_delimit]
      omega
    · intro s z _ b a ha bs as _ t ht
      simp only [out, afterFrame_delimit, firstFrame_delimit, decode_list_delimit,
        (decode_pair_fields ha).1, ht, Option.bind_some, Option.map_some, List.map_cons]
  · let pair (q : Bits) := firstFrame (firstFrame (afterFrame q))
    let out (q : Bits) := delimit (firstFrame (pair q)) ++ delimit (afterFrame (pair q))
    have hp : IsPolyTime pair := (polyAfterFrame.comp polyFirstFrame).comp polyFirstFrame
    have ho : IsPolyTime out :=
      polyPack (hp.comp polyFirstFrame) ((hp.comp polyAfterFrame).comp polyDelimit)
    refine hi.snd.snd.collect ho ?_ (fun _ as => as.flatMap fun c => [c.1.1, c.1.2])
      (fun _ => rfl) ?_
    · intro q
      have h₁ := length_frames (pair q)
      have h₂ := length_frames (firstFrame (afterFrame q))
      dsimp only [pair] at h₁
      simp only [out, pair, List.length_append, length_delimit]
      omega
    · intro s z _ b a ha bs as _ t ht
      obtain ⟨hu, hv⟩ := decode_pair_fields (decode_pair_fields ha).1
      simp only [out, pair, afterFrame_delimit, firstFrame_delimit, List.append_assoc,
        decode_list_delimit, hu, hv, ht, Option.bind_some, Option.map_some]
      rfl

private theorem Val.code (hi : Val R i) (hw : Val R w) (hr : Val R r) :
    Val R (fun z => code (i z) (w z) (r z)) :=
  hw.getD (hi.people.idx hr natEq) hi.fst.len

private theorem Val.free (hi : Val R i) (hw : Val R w) (hr : Val R r) :
    Test R (fun z => placement (i z) (w z) (r z) = none) :=
  ((hi.code hw hr).lt hi.fst.len).neg.congr fun _ => by simp [placement]

private theorem Val.post (hi : Val R i) (hw : Val R w) (hr : Val R r) (hh : Val R h) :
    Test R (fun z => placement (i z) (w z) (r z) = some (h z)) := by
  have hc := hi.code hw hr
  exact ((hc.lt hi.fst.len).and (hc.eq hh)).congr fun _ => by
    unfold placement; split <;> simp_all only [Option.some.injEq, true_and, false_and,
      reduceCtorEq]

private theorem Val.roster (hi : Val R i) (hw : Val R w) (hh : Val R h) :
    Val R (fun z => assigned (i z) (placement (i z) (w z)) (h z)) := by
  unfold assigned
  apply Val.filter hi.people
  exact (hi.up.post hw.up Val.arg hh.up).congr fun _ => decide_eq_true_iff.symm

private theorem Val.except (hl : Val R w) (hr : Val R r) :
    Val R (fun z => (w z).filter (· ≠ r z)) := by
  apply Val.filter hl
  exact (Val.arg.eq hr.up).neg.congr fun _ => decide_eq_true_iff.symm

private theorem Val.cap (hi : Val R i) (hh : Val R h) :
    Val R (fun z => capacity (i z) (h z)) := (hi.fst.getD hh (Val.const (0, []))).fst

private theorem Val.ranking (hi : Val R i) (hh : Val R h) :
    Val R (fun z => hospitalPrefs (i z) (h z)) := (hi.fst.getD hh (Val.const (0, []))).snd

private theorem Val.pref [DecidableEq α] (hl : Val R l) (hx : Val R x) (hy : Val R y)
    (eq : EqTest α) : Test R (fun z => Prefers (l z) (x z) (y z)) :=
  (hx.mem hl eq).and ((hy.mem hl eq).and ((hl.idx hx eq).lt (hl.idx hy eq)))

private theorem Val.somePref {rs : Γ → List ℕ} (hi : Val R i) (hh : Val R h)
    (hr : Val R r) (hs : Val R rs) :
    Test R (fun z => PrefersToSome (i z) (h z) (r z) (rs z)) := by
  unfold PrefersToSome
  apply Test.any hs
  exact (hi.up.ranking hh.up).pref hr.up Val.arg natEq

private theorem Val.vacancy (hi : Val R i) (hw : Val R w) (hh : Val R h) :
    Test R (fun z => Undersubscribed (i z) (placement (i z) (w z)) (h z)) :=
  (hi.roster hw hh).len.lt (hi.cap hh)

/-! ### Well-formedness and feasibility -/

private theorem Val.well (hi : Val R i) : Test R (fun z => WellFormed (i z)) := by
  unfold WellFormed
  refine Test.and (Test.all hi.fst ?_) (Test.and (Test.all hi.snd.fst ?_)
    (Test.and (Test.all hi.snd.snd ?_) (Test.and (hi.people.nodup natEq)
      (Test.and (Test.indices hi.fst ?_) (Test.and (Test.all hi.snd.fst ?_)
        (Test.all hi.snd.snd ?_))))))
  · exact ((Val.const 0).lt Val.arg.fst).and (Val.arg.snd.nodup natEq)
  · refine (Val.arg.snd.nodup natEq).and (Test.all Val.arg.snd ?_)
    exact Val.arg.lt hi.up.up.fst.len
  · refine (Val.arg.fst.fst.eq Val.arg.fst.snd).neg.and
      ((Val.arg.snd.nodup pairEq).and (Test.all Val.arg.snd ?_))
    exact (Val.arg.fst.lt hi.up.up.fst.len).and (Val.arg.snd.lt hi.up.up.fst.len)
  · refine Test.all (hi.up.ranking Val.arg) (Test.or (Test.any hi.up.up.snd.fst ?_)
      (Test.any hi.up.up.snd.snd ?_))
    · exact (Val.arg.fst.eq Val.arg.up).and (Val.arg.up.up.mem Val.arg.snd natEq)
    · refine Test.or ((Val.arg.fst.fst.eq Val.arg.up).and (Test.any Val.arg.snd ?_))
        ((Val.arg.fst.snd.eq Val.arg.up).and (Test.any Val.arg.snd ?_))
      · exact Val.arg.fst.eq Val.arg.up.up.up
      · exact Val.arg.snd.eq Val.arg.up.up.up
  · refine Test.all Val.arg.snd ?_
    exact Val.arg.up.fst.mem (hi.up.up.ranking Val.arg) natEq
  · refine Test.all Val.arg.snd ?_
    exact (Val.arg.up.fst.fst.mem (hi.up.up.ranking Val.arg.fst) natEq).and
      (Val.arg.up.fst.snd.mem (hi.up.up.ranking Val.arg.snd) natEq)

-- The two different conventions for a missing assignment are encoded in the `q` branch.
private theorem Test.single {p : Γ → ℕ → Prop} (hi : Val R i) (hw : Val R w) (hr : Val R r)
    (hp : Test R (fun z => p z (code (i z) (w z) (r z)))) :
    Test R (fun z => match placement (i z) (w z) (r z) with
      | none => True
      | some a => p z a) := by
  apply ((hi.free hw hr).or hp).congr
  intro z
  dsimp only [placement]
  split <;> simp

private theorem Test.joint {p : Γ → ℕ → ℕ → Prop} {q : Γ → Prop} {t : Γ → ℕ}
    (hi : Val R i) (hw : Val R w) (hr : Val R r) (ht : Val R t)
    (hp : Test R (fun z => p z (code (i z) (w z) (r z)) (code (i z) (w z) (t z))))
    (hq : Test R q) :
    Test R (fun z => match placement (i z) (w z) (r z), placement (i z) (w z) (t z) with
      | some a, some b => p z a b
      | _, _ => q z) := by
  have missing := (hi.free hw hr).or (hi.free hw ht)
  apply ((missing.neg.and hp).or (missing.and hq)).congr
  intro z
  dsimp only [placement]
  split_ifs <;> simp

private theorem Val.matching (hi : Val R i) (hw : Val R w) :
    Test R (fun z => IsMatching (i z) (placement (i z) (w z))) := by
  unfold IsMatching
  refine Test.and (Test.all hi.snd.fst ?_)
    (Test.and (Test.all hi.snd.snd ?_) (Test.indices hi.fst ?_))
  · refine Test.single hi.up hw.up Val.arg.fst ?_
    exact (hi.up.code hw.up Val.arg.fst).mem Val.arg.snd natEq
  · refine Test.or ((hi.up.free hw.up Val.arg.fst.fst).and (hi.up.free hw.up Val.arg.fst.snd))
      (Test.any Val.arg.snd ?_)
    exact (hi.up.up.post hw.up.up Val.arg.up.fst.fst Val.arg.fst).and
      (hi.up.up.post hw.up.up Val.arg.up.fst.snd Val.arg.snd)
  · exact (hi.up.roster hw.up Val.arg).len.le (hi.up.cap Val.arg)

private theorem Val.blockSingle (hi : Val R i) (hw : Val R w) :
    Test R (fun z => BlockedBySingle (i z) (placement (i z) (w z))) := by
  unfold BlockedBySingle
  refine Test.any hi.snd.fst (Test.any Val.arg.snd (Test.and ?_ ?_))
  · refine Test.single hi.up.up hw.up.up Val.arg.up.fst ?_
    exact Val.arg.up.snd.pref Val.arg (hi.up.up.code hw.up.up Val.arg.up.fst) natEq
  · exact (hi.up.up.vacancy hw.up.up Val.arg).or (hi.up.up.somePref Val.arg Val.arg.up.fst
      (hi.up.up.roster hw.up.up Val.arg))

private theorem Val.blockHospital (hi : Val R i) (hw : Val R w) :
    Test R (fun z => BlockedByCoupleAndHospital (i z) (placement (i z) (w z))) := by
  unfold BlockedByCoupleAndHospital
  refine Test.any hi.snd.snd ?_
  have hc : Val (extend R Couple) Prod.snd := Val.arg
  have ha := hi.up.code hw.up hc.fst.fst
  have hb := hi.up.code hw.up hc.fst.snd
  refine Test.joint hi.up hw.up hc.fst.fst hc.fst.snd (Test.or (Test.any hc.snd ?_)
    (Test.any hc.snd ?_)) ?_
  · exact (Val.arg.snd.eq hb.up).and ((hc.up.snd.pref Val.arg (ha.up.pair hb.up) pairEq).and
      ((hi.up.up.vacancy hw.up.up Val.arg.fst).or
        (hi.up.up.somePref Val.arg.fst hc.up.fst.fst
          ((hi.up.up.roster hw.up.up Val.arg.fst).except hc.up.fst.snd))))
  · exact (Val.arg.fst.eq ha.up).and ((hc.up.snd.pref Val.arg (ha.up.pair hb.up) pairEq).and
      ((hi.up.up.vacancy hw.up.up Val.arg.snd).or
        (hi.up.up.somePref Val.arg.snd hc.up.fst.snd
          ((hi.up.up.roster hw.up.up Val.arg.snd).except hc.up.fst.fst))))
  · exact ⟨_, polyHead (polyConst []), fun _ _ _ => by simp⟩

private theorem Val.jointPref {c : Γ → Couple} {p : Γ → ℕ × ℕ}
    (hi : Val R i) (hw : Val R w) (hc : Val R c) (hp : Val R p) :
    Test R (fun z => CouplePrefers (placement (i z) (w z)) (c z) (p z)) := by
  unfold CouplePrefers
  apply Test.joint hi hw hc.fst.fst hc.fst.snd
  · exact hc.snd.pref hp ((hi.code hw hc.fst.fst).pair (hi.code hw hc.fst.snd)) pairEq
  · exact hp.mem hc.snd pairEq

private theorem Val.blockPair (hi : Val R i) (hw : Val R w) :
    Test R (fun z => BlockedByCoupleAndPair (i z) (placement (i z) (w z))) := by
  unfold BlockedByCoupleAndPair
  refine Test.any hi.snd.snd (Test.any Val.arg.snd ?_)
  have hc : Val (extend R Couple) Prod.snd := Val.arg
  have hp : Val (extend (extend R Couple) (ℕ × ℕ)) Prod.snd := Val.arg
  have hI := hi.up (β := Couple) |>.up (β := ℕ × ℕ)
  have hW := hw.up (β := Couple) |>.up (β := ℕ × ℕ)
  have hA := hI.roster hW hp.fst
  have hB := hI.roster hW hp.snd
  have hC := hI.cap hp.fst
  have hsame := hp.fst.eq hp.snd
  have h₁ := hI.somePref hp.fst hc.up.fst.fst hA
  have h₂ := hI.somePref hp.fst hc.up.fst.snd hA
  have h₃ := hI.somePref hp.snd hc.up.fst.snd hB
  refine (hI.post hW hc.up.fst.fst hp.fst).neg.and
    ((hI.post hW hc.up.fst.snd hp.snd).neg.and ((hI.jointPref hW hc.up hp).and
      (Test.or ?_ (Test.or ?_ (Test.or ?_ ?_)))))
  · exact hsame.neg.and (((hI.vacancy hW hp.fst).or h₁).and ((hI.vacancy hW hp.snd).or h₃))
  · exact hsame.and ((hA.lengthAdd 2).le hC)
  · exact hsame.and (((hA.lengthAdd 1).eq hC).and (h₁.or h₂))
  · refine hsame.and ((hA.len.eq hC).and (Test.any hA ?_))
    exact ((hI.up.ranking hp.up.fst).pref hc.up.up.fst.fst Val.arg natEq).and
      (hI.up.somePref hp.up.fst hc.up.up.fst.snd (hA.up.except Val.arg))

/-! ### The verifier and the size of a witnessing certificate -/

private def accepts (i : Market) (w : List ℕ) : Prop :=
  WellFormed i ∧ IsMatching i (placement i w) ∧ IsMMStable i (placement i w)

-- At the outermost level the two components are arbitrary strings. Require them to decode
-- before using the computation on decoded environments.
private theorem exists_accepts_verifier :
    ∃ v : Bits × Bits → Bool, IsPolyTime v ∧ ∀ x w, v (x, w) = true ↔
      ∃ i t, bitDecode x = some i ∧ bitDecode w = some t ∧ accepts i t := by
  let X := unframeBits ∘ firstFrame
  let W := unframeBits ∘ afterFrame
  let input (s : Bits) (z : Market × List ℕ) :=
    bitDecode (X s) = some z.1 ∧ bitDecode (W s) = some z.2
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx : IsPolyTime X := polyFirstFrame.comp hu
  have hw : IsPolyTime W := polyAfterFrame.comp hu
  have hi : Val input Prod.fst := ⟨_, hx, fun _ _ h => h.1⟩
  have ht : Val input Prod.snd := ⟨_, hw, fun _ _ h => h.2⟩
  have test : Test input (fun z => accepts z.1 z.2) :=
    hi.well.and ((hi.matching ht).and ((hi.blockSingle ht).neg.and
      ((hi.blockHospital ht).neg.and (hi.blockPair ht).neg)))
  obtain ⟨g, hg, eg⟩ := test
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hp := polyDecodable_prod hn hn
  have hs := polyDecodable_list (polyDecodable_prod hn hl)
  have hM : PolyDecodable Market := polyDecodable_prod hs (polyDecodable_prod hs
    (polyDecodable_list (polyDecodable_prod hp (polyDecodable_list hp))))
  let f (s : Bits) := (bitDecode (α := Market) (X s)).isSome &&
    (bitDecode (α := List ℕ) (W s)).isSome && g s
  have hf : IsPolyTime f := combine Bool.and (combine Bool.and (hM _ hx) (hl _ hw)) hg
  refine ⟨fun q => f (bitEncode q), polyFromRaw hf (fun _ => rfl), fun x w => ?_⟩
  let s := bitEncode (x, w)
  have e : s = delimit (bitEncode x) ++ bitEncode w := rfl
  have ex : X s = x := by simp [X, e, unframeBits_encode]
  have ew : W s = w := by simp [W, e, unframeBits_encode]
  change f s = true ↔ _
  simp only [f, ex, ew, Bool.and_eq_true, Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hg'⟩
    exact ⟨a, b, ha, hb, (eg s (a, b) (by simp [input, ex, ew, ha, hb])).mp hg'⟩
  · rintro ⟨a, b, ha, hb, h⟩
    exact ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, (eg s (a, b) (by simp [input, ex, ew, ha, hb])).mpr h⟩

private def witness (a : Market) (M : ℕ → Option ℕ) :=
  (residents a).map fun u => (M u).getD a.1.length

private theorem postBound {a : Market} {M : ℕ → Option ℕ} (hf : WellFormed a)
    (hm : IsMatching a M) {u : ℕ} (hu : u ∈ residents a) {j : ℕ} (hj : M u = some j) :
    j < a.1.length := by
  rcases List.mem_append.mp hu with hs | hc
  · obtain ⟨s, hs', rfl⟩ := List.mem_map.mp hs
    have h := hm.1 s hs'
    rw [hj] at h
    exact (hf.2.1 s hs').2 j h
  · obtain ⟨c, hc, hu⟩ := List.mem_flatMap.mp hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hm.2.1 c hc with ⟨h₁, h₂⟩ | ⟨p, hp, h₁, h₂⟩
    · rcases hu with rfl | rfl <;> simp [h₁, h₂] at hj
    · obtain ⟨ha, hb⟩ := (hf.2.2.1 c hc).2.2 p hp
      rcases hu with rfl | rfl
      · rw [h₁] at hj; exact Option.some.inj hj ▸ ha
      · rw [h₂] at hj; exact Option.some.inj hj ▸ hb

private theorem short {a : Market} {M : ℕ → Option ℕ} {x : Bits} (hx : bitDecode x = some a)
    (hf : WellFormed a) (hm : IsMatching a M) :
    (bitEncode (witness a M)).length ≤ (3 * x.length + 1) * (2 * (3 * x.length + 1) + 1) := by
  have hh : a.1.length ≤ x.length := decoded_fst_list_length_le hx
  have hs : a.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have hc : a.2.2.length ≤ (afterFrame x).length :=
    decoded_snd_list_length_le (decode_pair_fields hx).2
  apply bounded_nat_list_encode_length_le
  · have := length_afterFrame_le x
    simp only [witness, residents, List.length_map, List.length_append, List.length_flatMap,
      List.length_cons, List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul]
    omega
  · intro j hj
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hj
    cases e : M u with
    | none => simpa using (show a.1.length < 3 * x.length + 1 by omega)
    | some k =>
      have := postBound hf hm hu e
      change k < _
      omega

-- Only listed residents are queried. In particular, reconstructing the assignment need not
-- preserve the arbitrary values of `M` on numbers that do not name a resident.
private theorem complete {a : Market} {M : ℕ → Option ℕ} (hf : WellFormed a)
    (hm : IsMatching a M) (hs : IsMMStable a M) : accepts a (witness a M) := by
  let N := placement a (witness a M)
  have agree (u : ℕ) (hu : u ∈ residents a) : N u = M u := by
    simp only [N, placement, code, witness, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_idxOf hu, Option.map_some, Option.getD_some]
    cases e : M u with
    | none => simp
    | some k => simp [postBound hf hm hu e]
  have roster (h : ℕ) : assigned a N h = assigned a M h := by
    apply List.filter_congr
    intro u hu
    rw [agree u hu]
  have single (s) (he : s ∈ a.2.1) : N s.1 = M s.1 :=
    agree _ (List.mem_append_left _ (List.mem_map.mpr ⟨s, he, rfl⟩))
  have first (c) (he : c ∈ a.2.2) : N c.1.1 = M c.1.1 :=
    agree _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, he, by simp⟩))
  have second (c) (he : c ∈ a.2.2) : N c.1.2 = M c.1.2 :=
    agree _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, he, by simp⟩))
  change WellFormed a ∧ IsMatching a N ∧ IsMMStable a N
  refine ⟨hf, ?_, ?_, ?_, ?_⟩
  · simpa +contextual only [IsMatching, single, first, second, roster] using hm
  · rintro ⟨s, he, j, hj, h⟩
    apply hs.1
    refine ⟨s, he, j, hj, ?_⟩
    simpa only [single s he, Undersubscribed, roster] using h
  · rintro ⟨c, he, h⟩
    apply hs.2.1
    refine ⟨c, he, ?_⟩
    simpa only [first c he, second c he, Undersubscribed, roster] using h
  · rintro ⟨c, he, p, hp, h⟩
    apply hs.2.2
    refine ⟨c, he, p, hp, ?_⟩
    simpa only [CouplePrefers, first c he,
      second c he, Undersubscribed, roster] using h

/-- **HOSPITALS/RESIDENTS WITH COUPLES belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem hospitalsResidentsWithCouples_mem_NP :
    hospitalsResidentsWithCouplesDec ∈ Cslib.Complexity.NP := by
  obtain ⟨v, hv, ev⟩ := exists_accepts_verifier
  let p : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + 1
  refine ⟨p * (Polynomial.C 2 * p + 1), v, hv, fun x => ?_⟩
  cases hx : bitDecode (α := Market) x with
  | none => simp [hospitalsResidentsWithCouplesDec, hx, ev]
  | some a =>
    simp only [hospitalsResidentsWithCouplesDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hf, M, hm, hs⟩
      refine ⟨bitEncode (witness a M), ?_, (ev _ _).mpr
        ⟨a, witness a M, hx, bitDecode_bitEncode _, complete hf hm hs⟩⟩
      simpa [p] using short hx hf hm
    · rintro ⟨w, -, hw⟩
      obtain ⟨i, t, hi, -, hf, hm, hs⟩ := (ev x w).mp hw
      obtain rfl := Option.some.inj (hx.symm.trans hi)
      exact ⟨hf, placement _ t, hm, hs⟩

end MetaMathlibExt.Complexity.NPComplete.HospitalsResidentsWithCouples
