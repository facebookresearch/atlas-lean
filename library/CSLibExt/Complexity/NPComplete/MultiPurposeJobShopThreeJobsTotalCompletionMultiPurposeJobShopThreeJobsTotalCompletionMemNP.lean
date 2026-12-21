/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobsTotalCompletionDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.SSVerifierSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Forall2
import Mathlib.Tactic.FinCases

/-!
# NP membership for the three-job multipurpose-machine job shop

This module proves `multiPurposeJobShopThreeJobsTotalCompletion_mem_NP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobsTotalCompletion

section Helpers

open MultiPurposeJobShopThreeJobs
  (MPMJobShopInstance Operation opLength eligible IsMPMJobShopSchedule MPMWellFormed)
open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding
open FrameLoop StreamScan
open Cslib.Complexity.Karp (encodeSS isPolyTime_ssCheck)
open Cslib.Complexity.Karp.SSVerify (ssCheck ssCheck_encode)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode length_normalizeNat_le)
open Cslib.Complexity.FramedCNF.NormalizeMachine (isPolyTime_normalizeNat)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Bits := List Bool
private abbrev Job := List (ℕ × List ℕ)
-- Machine, start time, and end time.
private abbrev Row := ℕ × ℕ × ℕ
-- Each job supplies an upper bound on its completion time and its operation rows.
private abbrev JobWitness := ℕ × List Row
-- The last field is the slack in the total completion bound.
private abbrev Witness := List JobWitness × ℕ

private abbrev mid (x : Bits) : Bits := firstFrame (afterFrame x)
private abbrev suffix (x : Bits) : Bits := afterFrame (afterFrame x)
private abbrev atJob (j : ℕ) (x : Bits) : Bits := frameAt (encodeNat j) x
private abbrev natEq (a b : Bits) : Bool := decide (decodeNat a = decodeNat b)
private abbrev natLE (a b : Bits) : Bool := !decide (decodeNat b < decodeNat a)

private def sumCheck (target : Bits) (terms : List Bits) : Bool :=
  ssCheck (delimit (normalizeNat target) ++
    terms.flatMap (fun t => delimit (normalizeNat t))) (List.replicate terms.length true)

private theorem sumCheck_spec (target : Bits) (terms : List Bits) :
    sumCheck target terms = true ↔ (terms.map decodeNat).sum = decodeNat target := by
  unfold sumCheck
  rw [normalizeNat_eq_encode_decode]
  have ht : terms.flatMap (fun t => delimit (normalizeNat t)) =
      (terms.map decodeNat).flatMap (fun n => delimit (encodeNat n)) := by
    simp only [List.flatMap_map, normalizeNat_eq_encode_decode]
  rw [ht]
  change ssCheck (encodeSS (terms.map decodeNat) (decodeNat target))
    (List.replicate terms.length true) = true ↔ _
  -- The machine selects all the summands.
  rw [ssCheck_encode, Cslib.Complexity.SSVerifierSum.pick_all _ _ (by simp)]

private def validOp (o r : Bits) : Bool :=
  anyF (fun a m => natEq a m) (firstFrame r) (afterFrame o) &&
  allF (fun _ m => natLE (encodeNat 1) m && natLE m (encodeNat 3)) [] (afterFrame o) &&
  sumCheck (suffix r) [mid r, firstFrame o]

-- Pair each start with the previous end. The two added rows supply time zero and the
-- claimed completion bound.
private def jobCheck (job cert : Bits) : Bool :=
  !job.isEmpty &&
  all2 (fun _ => validOp) [] job (afterFrame cert) &&
  all2 (fun _ a b => natLE (suffix a) (mid b)) []
    (delimit (bitEncode ((0, 0, 0) : Row)) ++ afterFrame cert)
    (afterFrame cert ++ delimit (delimit [] ++ delimit (firstFrame cert)))

private def separate (a b : Bits) : Bool :=
  !natEq (firstFrame a) (firstFrame b) || natEq (mid a) (suffix a) ||
    natEq (mid b) (suffix b) || natLE (suffix a) (mid b) || natLE (suffix b) (mid a)

private def crossCheck (a b : Bits) : Bool :=
  allF (fun bs r => allF separate r bs) (afterFrame b) (afterFrame a)

private def check (x w : Bits) : Bool :=
  let jobs := mid x
  let certs := firstFrame w
  let a := atJob 0 certs
  let b := atJob 1 certs
  let c := atJob 2 certs
  (bitDecode (α := MPMJobShopInstance) x).isSome &&
  (bitDecode (α := Witness) w).isSome &&
  natEq (firstFrame x) (encodeNat 3) &&
  frameCountEq (encodeNat 3) jobs &&
  all2 (fun _ => jobCheck) [] jobs certs &&
  crossCheck a b && crossCheck a c && crossCheck b c &&
  sumCheck (suffix x) [firstFrame a, firstFrame b, firstFrame c, afterFrame w]

private theorem polyFirst {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun x => firstFrame (f x)) := hf.comp polyFirstFrame

private theorem polyAfter {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun x => afterFrame (f x)) := hf.comp polyAfterFrame

private theorem polyLE {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => natLE (f x) (g x)) := polyNotB (polyNatLt hg hf)

private theorem polySumTerms (fs : List (Bits → Bits))
    (h : ∀ f ∈ fs, IsPolyTime f) :
    IsPolyTime (fun s => fs.flatMap (fun f => delimit (normalizeNat (f s)))) := by
  induction fs with
  | nil => exact polyConst []
  | cons f fs ih =>
    exact polyPack ((h f (by simp)).comp isPolyTime_normalizeNat)
      (ih fun g hg => h g (by simp [hg]))

private theorem polySum {t : Bits → Bits} {fs : List (Bits → Bits)}
    (ht : IsPolyTime t) (hf : ∀ f ∈ fs, IsPolyTime f) :
    IsPolyTime (fun x => sumCheck (t x) (fs.map (fun f => f x))) := by
  have h := (polyPair (polyPack (ht.comp isPolyTime_normalizeNat) (polySumTerms fs hf))
    (polyConst (List.replicate fs.length true))).comp isPolyTime_ssCheck
  simpa [Function.comp_def, sumCheck, List.flatMap_map] using h

private theorem polyValidOp {o r : Bits → Bits} (ho : IsPolyTime o) (hr : IsPolyTime r) :
    IsPolyTime (fun s => validOp (o s) (r s)) := by
  unfold validOp
  refine IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and ?_ ?_) ?_
  · exact polyAnyF (P := natEq) (polyNatEq polyFirstFrame polyAfterFrame)
      (polyFirst hr) (polyAfter ho)
  · exact polyAllF (P := fun _ m => natLE (encodeNat 1) m && natLE m (encodeNat 3))
      (IsPolyTime.combine Bool.and (polyLE (polyConst _) polyAfterFrame)
      (polyLE polyAfterFrame (polyConst _))) (polyConst []) (polyAfter ho)
  · apply polySum (fs := [fun s => mid (r s), fun s => firstFrame (o s)])
      (polyAfter (polyAfter hr))
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro f (rfl | rfl)
    · exact polyFirst (polyAfter hr)
    · exact polyFirst ho

private theorem polyJob {j c : Bits → Bits} (hj : IsPolyTime j) (hc : IsPolyTime c) :
    IsPolyTime (fun s => jobCheck (j s) (c s)) := by
  unfold jobCheck
  refine IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and (polyNotB (hj.comp polyIsEmpty)) ?_) ?_
  · exact polyAll2 (P := fun _ => validOp)
      (polyValidOp (polyFirst polyAfterFrame) (polyAfter polyAfterFrame))
      (polyConst []) hj (polyAfter hc)
  · exact polyAll2 (P := fun _ a b => natLE (suffix a) (mid b))
      (polyLE (polyAfter (polyAfter (polyFirst polyAfterFrame)))
      (polyFirst (polyAfter (polyAfter polyAfterFrame)))) (polyConst [])
      (polyAppend (polyConst _) (polyAfter hc))
      (polyAppend (polyAfter hc)
        ((polyPack (polyConst []) ((polyFirst hc).comp polyDelimit)).comp polyDelimit))

private theorem polySeparate {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => separate (a s) (b s)) := by
  unfold separate
  have h₁ := polyNotB (polyNatEq (polyFirst ha) (polyFirst hb))
  have h₂ := polyNatEq (polyFirst (polyAfter ha)) (polyAfter (polyAfter ha))
  have h₃ := polyNatEq (polyFirst (polyAfter hb)) (polyAfter (polyAfter hb))
  have h₄ := polyLE (polyAfter (polyAfter ha)) (polyFirst (polyAfter hb))
  have h₅ := polyLE (polyAfter (polyAfter hb)) (polyFirst (polyAfter ha))
  exact IsPolyTime.combine Bool.or
    (IsPolyTime.combine Bool.or (IsPolyTime.combine Bool.or (IsPolyTime.combine Bool.or h₁ h₂)
      h₃) h₄) h₅

private theorem polyCross {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => crossCheck (a s) (b s)) :=
  polyAllF (P := fun bs r => allF separate r bs)
    (polyAllF (P := separate) (polySeparate polyFirstFrame polyAfterFrame)
      polyAfterFrame polyFirstFrame)
    (polyAfter hb) (polyAfter ha)

private theorem polyCheckRaw {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime (fun s => check (x s) (w s)) := by
  have hj := polyFirst (polyAfter hx)
  have hc := polyFirst hw
  have hAt (j : ℕ) : IsPolyTime (fun s => atJob j (firstFrame (w s))) :=
    polyFrameAt (polyConst _) hc
  have h₁ := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list
        (polyDecodable_prod polyDecodable_nat (polyDecodable_list polyDecodable_nat))))
      polyDecodable_nat) _ hx
  have h₂ := polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat))))) polyDecodable_nat _ hw
  have h₃ := polyNatEq (polyFirst hx) (polyConst (encodeNat 3))
  have h₄ := polyFrameCountEq (polyConst (encodeNat 3)) hj
  have h₅ := polyAll2 (P := fun _ => jobCheck)
    (polyJob (polyFirst polyAfterFrame) (polyAfter polyAfterFrame)) (polyConst []) hj hc
  unfold check
  have h := IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and h₁ h₂) h₃
  have h := IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and h h₄) h₅
  have h := IsPolyTime.combine Bool.and h (polyCross (hAt 0) (hAt 1))
  have h := IsPolyTime.combine Bool.and h (polyCross (hAt 0) (hAt 2))
  have h := IsPolyTime.combine Bool.and h (polyCross (hAt 1) (hAt 2))
  refine IsPolyTime.combine Bool.and h ?_
  apply polySum (fs := [fun s => firstFrame (atJob 0 (firstFrame (w s))),
    fun s => firstFrame (atJob 1 (firstFrame (w s))),
    fun s => firstFrame (atJob 2 (firstFrame (w s))), fun s => afterFrame (w s)])
    (polyAfter (polyAfter hx))
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro f (rfl | rfl | rfl | rfl)
  · exact polyFirst (hAt 0)
  · exact polyFirst (hAt 1)
  · exact polyFirst (hAt 2)
  · exact polyAfter hw

private theorem polyCheck : IsPolyTime (fun q : Bits × Bits => check q.1 q.2) := by
  have hu : IsPolyTime unframeBits := polyBlocks [] (fun b => [b]) (fun _ => [])
  have h := polyCheckRaw (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
  have h' := h.comp isPolyTime_singleton
  apply polyEncoded h'
  intro ⟨x, w⟩
  change [check (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w)))
    (unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w)))] = _
  -- The product encoding frames encoded lists, so strip the list framing before checking.
  simp only [firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

-- The following predicates describe the checks on decoded data.
private def GoodOp (o : ℕ × List ℕ) (r : Row) : Prop :=
  r.1 ∈ o.2 ∧ (∀ m ∈ o.2, 1 ≤ m ∧ m ≤ 3) ∧ r.2.1 + o.1 = r.2.2

private def Precedes (a b : Row) : Prop := a.2.2 ≤ b.2.1

private def GoodJob (job : Job) (cert : JobWitness) : Prop :=
  job ≠ [] ∧ List.Forall₂ GoodOp job cert.2 ∧
    List.Forall₂ Precedes ((0, 0, 0) :: cert.2) (cert.2 ++ [(0, cert.1, 0)])

private def Compatible (a b : Row) : Prop :=
  a.1 ≠ b.1 ∨ a.2.1 = a.2.2 ∨ b.2.1 = b.2.2 ∨ Precedes a b ∨ Precedes b a

private def CompatibleJobs (a b : JobWitness) : Prop :=
  ∀ r ∈ a.2, ∀ t ∈ b.2, Compatible r t

private def GoodWitness (i : MPMJobShopInstance) (w : Witness) : Prop :=
  i.1 = 3 ∧ i.2.1.length = 3 ∧ List.Forall₂ GoodJob i.2.1 w.1 ∧
    (∀ j k : Fin w.1.length, j < k → CompatibleJobs (w.1.get j) (w.1.get k)) ∧
    (w.1.map Prod.fst).sum + w.2 = i.2.2

private theorem nat_of_decode {b : Bits} {n : ℕ} (h : bitDecode b = some n) :
    decodeNat b = n := Option.some.inj h

private theorem natLE_spec (a b : Bits) :
    natLE a b = true ↔ decodeNat a ≤ decodeNat b := by
  simp

private theorem decode_terminal (b : Bits) :
    bitDecode (α := Row) (delimit [] ++ delimit b) = some (0, decodeNat b, 0) := by
  rw [← List.append_nil (delimit b)]
  rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
  change (some (0 : ℕ)).bind (fun a =>
    (bitDecode (α := ℕ × ℕ) (delimit b ++ [])).map (a, ·)) = _
  rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
  rfl

private theorem decode_list_append {α : Type} [BitstringEncoding α] {x y : Bits}
    {xs ys : List α} (hx : bitDecode x = some xs) (hy : bitDecode y = some ys) :
    bitDecode (x ++ y) = some (xs ++ ys) := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some xs at hx
  change (undelimitBlocks y).bind (List.mapM bitDecode) = some ys at hy
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨cs, hc, hn⟩ := Option.bind_eq_some_iff.mp hy
  rw [blocks_decode_sound hb, blocks_decode_sound hc, ← List.flatten_append, ← List.map_append]
  change (undelimitBlocks (((bs ++ cs).map delimit).flatten)).bind
    (List.mapM bitDecode) = _
  rw [undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_append, hm, hn]
  rfl

private theorem decode_list_ne_nil {α : Type} [BitstringEncoding α] {x : Bits} {xs : List α}
    (h : bitDecode x = some xs) : (!x.isEmpty) = true ↔ xs ≠ [] := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some xs at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  rw [blocks_decode_sound hb]
  cases hf with
  | nil => simp
  | @cons b a bs as hba hrel =>
    change (!(delimit b ++ (bs.map delimit).flatten).isEmpty) = true ↔ a :: as ≠ []
    cases b <;> simp [delimit]

private theorem lockstep_spec {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {P : Bits → Bits → Bits → Bool} {Q : α → β → Prop} {c xs ys : Bits}
    {as : List α} {bs : List β} (hx : bitDecode xs = some as) (hy : bitDecode ys = some bs)
    (hPQ : ∀ x y a b, bitDecode x = some a → bitDecode y = some b →
      (P c x y = true ↔ Q a b)) :
    all2 P c xs ys = true ↔ List.Forall₂ Q as bs := by
  classical
  rw [all2_decode (Q := fun a b => decide (Q a b)) hx hy]
  · simp [List.forall₂_iff_zip, List.all_eq_true]
  · intro x y a b ha hb
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using hPQ x y a b ha hb

private theorem validOp_spec {x y : Bits} {o : ℕ × List ℕ} {r : Row}
    (ho : bitDecode x = some o) (hr : bitDecode y = some r) :
    validOp x y = true ↔ GoodOp o r := by
  obtain ⟨p, ms⟩ := o
  obtain ⟨m, s, e⟩ := r
  obtain ⟨hp, hms⟩ := decode_pair_fields ho
  obtain ⟨hm, hrest⟩ := decode_pair_fields hr
  obtain ⟨hs, he⟩ := decode_pair_fields hrest
  have hmem := anyF_decode (P := natEq) (Q := fun t => decide (m = t))
    (c := firstFrame y) hms (fun b t ht => by
      change decide (decodeNat (firstFrame y) = decodeNat b) = _
      rw [nat_of_decode hm, nat_of_decode ht])
  have hbound := allF_decode (P := fun _ b => natLE (encodeNat 1) b && natLE b (encodeNat 3))
    (Q := fun t => decide (1 ≤ t ∧ t ≤ 3)) (c := []) hms (fun b t ht => by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, natLE_spec, nat_of_decode ht, decode_encodeNat,
        decide_eq_true_eq])
  simp only [validOp, Bool.and_eq_true, hmem, hbound, List.any_eq_true, List.all_eq_true,
    decide_eq_true_eq, sumCheck_spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, nat_of_decode hp, nat_of_decode hs, nat_of_decode he, GoodOp]
  simp [eq_comm, and_assoc]

private theorem jobCheck_spec {x y : Bits} {job : Job} {cert : JobWitness}
    (hj : bitDecode x = some job) (hc : bitDecode y = some cert) :
    jobCheck x y = true ↔ GoodJob job cert := by
  obtain ⟨n, rows⟩ := cert
  obtain ⟨hn, hr⟩ := decode_pair_fields hc
  have hleft : bitDecode (delimit (bitEncode ((0, 0, 0) : Row)) ++ afterFrame y) =
      some ((0, 0, 0) :: rows) := by
    rw [decode_list_delimit, bitDecode_bitEncode, hr]
    rfl
  have hlast : bitDecode (α := List Row) (delimit (delimit [] ++ delimit (firstFrame y))) =
      some [(0, n, 0)] := by
    rw [← List.append_nil (delimit _), decode_list_delimit, decode_terminal, nat_of_decode hn]
    rfl
  have hright := decode_list_append hr hlast
  have hop := lockstep_spec (P := fun _ => validOp) (Q := GoodOp) (c := []) hj hr
    (fun _ _ _ _ => validOp_spec)
  have ho := lockstep_spec (P := fun _ a b => natLE (suffix a) (mid b)) (Q := Precedes)
    (c := []) hleft hright (fun a b ra rb ha hb => by
      obtain ⟨_, sa, ea⟩ := ra
      obtain ⟨_, sb, eb⟩ := rb
      have hae := (decode_pair_fields (decode_pair_fields ha).2).2
      have hbs := (decode_pair_fields (decode_pair_fields hb).2).1
      simp only [natLE_spec, Precedes, nat_of_decode hae, nat_of_decode hbs])
  simp only [jobCheck, GoodJob, Bool.and_eq_true, decode_list_ne_nil hj, hop, ho]
  tauto

private theorem separate_spec {a b : Bits} {r t : Row}
    (ha : bitDecode a = some r) (hb : bitDecode b = some t) :
    separate a b = true ↔ Compatible r t := by
  obtain ⟨m, s, e⟩ := r
  obtain ⟨m', s', e'⟩ := t
  obtain ⟨hm, h₁⟩ := decode_pair_fields ha
  obtain ⟨hs, he⟩ := decode_pair_fields h₁
  obtain ⟨hm', h₂⟩ := decode_pair_fields hb
  obtain ⟨hs', he'⟩ := decode_pair_fields h₂
  simp only [separate, Bool.or_eq_true, Nat.not_lt, natEq, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, nat_of_decode hm, nat_of_decode hs,
    nat_of_decode he, nat_of_decode hm', nat_of_decode hs', nat_of_decode he',
    Compatible, Precedes]
  tauto

private theorem crossCheck_spec {a b : Bits} {x y : JobWitness}
    (ha : bitDecode a = some x) (hb : bitDecode b = some y) :
    crossCheck a b = true ↔ CompatibleJobs x y := by
  classical
  obtain ⟨c, rs⟩ := x
  obtain ⟨d, ts⟩ := y
  obtain ⟨_, hrs⟩ := decode_pair_fields ha
  obtain ⟨_, hts⟩ := decode_pair_fields hb
  unfold crossCheck CompatibleJobs
  rw [allF_decode (Q := fun r => ts.all (fun t => decide (Compatible r t))) hrs]
  · simp [List.all_eq_true]
  · intro r a hra
    apply allF_decode hts
    intro t b htb
    apply Bool.eq_iff_iff.mpr
    simpa using separate_spec hra htb

private theorem three_of_length {α : Type} {xs : List α} (h : xs.length = 3) :
    ∃ a b c, xs = [a, b, c] := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, xs⟩⟩⟩ <;> simp_all

private theorem check_spec {x w : Bits} {i : MPMJobShopInstance} {v : Witness}
    (hx : bitDecode x = some i) (hw : bitDecode w = some v) :
    check x w = true ↔ GoodWitness i v := by
  obtain ⟨m, jobs, K⟩ := i
  obtain ⟨certs, slack⟩ := v
  obtain ⟨hm, hrest⟩ := decode_pair_fields hx
  obtain ⟨hj, hK⟩ := decode_pair_fields hrest
  obtain ⟨hc, hs⟩ := decode_pair_fields hw
  have hL := lockstep_spec (P := fun _ => jobCheck) (Q := GoodJob) (c := []) hj hc
    (fun _ _ _ _ => jobCheck_spec)
  simp only [check, hx, hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    natEq, decode_encodeNat, nat_of_decode hm, decide_eq_true_eq, frameCountEq_decode hj,
    hL, GoodWitness]
  by_cases hj3 : jobs.length = 3
  · by_cases hc3 : certs.length = 3
    · obtain ⟨a, b, c, rfl⟩ := three_of_length hc3
      have ha : bitDecode (atJob 0 (firstFrame w)) = some a :=
        frameAt_decode hc (by simp [decode_encodeNat])
      have hb : bitDecode (atJob 1 (firstFrame w)) = some b :=
        frameAt_decode hc (by simp [decode_encodeNat])
      have hcc : bitDecode (atJob 2 (firstFrame w)) = some c :=
        frameAt_decode hc (by simp [decode_encodeNat])
      have hval (p : Bits) (z : JobWitness) (hd : bitDecode p = some z) :
          decodeNat (firstFrame p) = z.1 := by
        obtain ⟨n, rs⟩ := z
        exact nat_of_decode (decode_pair_fields hd).1
      have hcross :
          (∀ j k : Fin [a, b, c].length, j < k →
            CompatibleJobs ([a, b, c].get j) ([a, b, c].get k)) ↔
            CompatibleJobs a b ∧ CompatibleJobs a c ∧ CompatibleJobs b c := by
        constructor
        · intro h
          exact ⟨h 0 1 (by change (0 : ℕ) < 1; decide),
            h 0 2 (by change (0 : ℕ) < 2; decide), h 1 2 (by change (1 : ℕ) < 2; decide)⟩
        · rintro ⟨hab, hac, hbc⟩ j k hjk
          fin_cases j <;> fin_cases k <;> first | exact hab | exact hac | exact hbc |
            (simp only [Fin.lt_def, List.length_cons, List.length_nil] at hjk; omega)
      simp only [crossCheck_spec ha hb, crossCheck_spec ha hcc, crossCheck_spec hb hcc,
        sumCheck_spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        hval _ _ ha, hval _ _ hb, hval _ _ hcc, nat_of_decode hs, nat_of_decode hK, hcross,
        Nat.add_assoc]
      tauto
    · have hn : ¬List.Forall₂ GoodJob jobs certs := fun h => hc3 (h.length_eq.symm.trans hj3)
      simp [hn]
  · tauto

private theorem get_forall₂ {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) (k : ℕ) (hx : k < xs.length) (hy : k < ys.length) :
    R (xs.get ⟨k, hx⟩) (ys.get ⟨k, hy⟩) :=
  (List.forall₂_iff_get.mp h).2 k hx hy

private theorem padded_order {n : ℕ} (r : Fin n → Row) (C : ℕ) :
    List.Forall₂ Precedes ((0, 0, 0) :: List.ofFn r)
      (List.ofFn r ++ [(0, C, 0)]) ↔
      (∀ k l : Fin n, l.val = k.val + 1 → Precedes (r k) (r l)) ∧
      (∀ k : Fin n, k.val + 1 = n → (r k).2.2 ≤ C) := by
  constructor
  · intro h
    constructor
    · intro k l hkl
      have hl : k.val + 1 < n := hkl ▸ l.isLt
      have he : l = ⟨k.val + 1, hl⟩ := Fin.ext hkl
      subst l
      have hh := get_forall₂ h (k.val + 1) (by simp) (by simp)
      rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_cons_succ,
        List.getElem_append_left (by simpa using hl)] at hh
      simpa only [List.getElem_ofFn] using hh
    · intro k hk
      have hh := get_forall₂ h (k.val + 1) (by simp) (by simp)
      rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_cons_succ,
        List.getElem_ofFn, List.getElem_append_right (by simp; omega)] at hh
      simpa [List.length_ofFn, hk, Precedes] using hh
  · rintro ⟨hstep, hend⟩
    apply List.forall₂_iff_get.mpr
    refine ⟨by simp, ?_⟩
    intro k hk hl
    simp only [List.get_eq_getElem]
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      have hk' : k < n := by simpa using hk
      rw [List.getElem_cons_succ, List.getElem_ofFn]
      by_cases hlt : k + 1 < n
      · rw [List.getElem_append_left (by simpa using hlt), List.getElem_ofFn]
        exact hstep ⟨k, hk'⟩ ⟨k + 1, hlt⟩ rfl
      · have he : k + 1 = n := by omega
        rw [List.getElem_append_right (by simp; omega)]
        simpa [List.length_ofFn, he, Precedes] using hend ⟨k, hk'⟩ he

private theorem ordered {n : ℕ} (r : Fin n → Row) (hle : ∀ k, (r k).2.1 ≤ (r k).2.2)
    (hstep : ∀ k l : Fin n, l.val = k.val + 1 → Precedes (r k) (r l))
    (k l : Fin n) (hkl : k < l) : Precedes (r k) (r l) := by
  have go (m : ℕ) : ∀ (hm : m < n), k.val < m → Precedes (r k) (r ⟨m, hm⟩) := by
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm hk
      have hmn : m < n := by omega
      have hv := hstep ⟨m, hmn⟩ ⟨m + 1, hm⟩ rfl
      by_cases he : k.val = m
      · have h : k = ⟨m, hmn⟩ := Fin.ext he
        exact h ▸ hv
      · exact (ih hmn (by omega)).trans ((hle ⟨m, hmn⟩).trans hv)
  exact go l.val l.isLt hkl

private def lastIndex {α : Type} (xs : List α) (h : xs ≠ []) : Fin xs.length :=
  ⟨xs.length - 1, by cases xs <;> simp_all⟩

private theorem lastIndex_eq {α : Type} {xs : List α} (h : xs ≠ []) (k : Fin xs.length)
    (hk : k.val + 1 = xs.length) : lastIndex xs h = k :=
  Fin.ext (by simp [lastIndex]; omega)

private theorem lastIndex_last {α : Type} {xs : List α} (h : xs ≠ []) :
    (lastIndex xs h).val + 1 = xs.length := by
  cases xs with
  | nil => exact (h rfl).elim
  | cons a xs => simp [lastIndex]

private theorem compatible_symm {r t : Row} (h : Compatible r t) : Compatible t r := by
  rcases h with h | h | h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

private theorem sound {i : MPMJobShopInstance} {v : Witness}
    (h : GoodWitness i v) :
    WellFormed i ∧ MultiPurposeJobShopThreeJobsTotalCompletionFeasible i := by
  obtain ⟨hm, h3, hjobs, hcross, hsum⟩ := h
  let jv (j : Fin i.2.1.length) : Fin v.1.length := ⟨j.val, hjobs.length_eq ▸ j.isLt⟩
  let cert (j : Fin i.2.1.length) := v.1.get (jv j)
  have hj (j : Fin i.2.1.length) : GoodJob (i.2.1.get j) (cert j) :=
    get_forall₂ hjobs j.val j.isLt (jv j).isLt
  have hlen (j : Fin i.2.1.length) : (i.2.1.get j).length = (cert j).2.length :=
    (hj j).2.1.length_eq
  let rows (j : Fin i.2.1.length) (k : Fin (i.2.1.get j).length) : Row :=
    (cert j).2.get ⟨k.val, (hlen j) ▸ k.isLt⟩
  have hor (j : Fin i.2.1.length) : List.ofFn (rows j) = (cert j).2 := by
    apply List.ext_get
    · simpa using hlen j
    · intro k hk hk'
      simp [rows, List.get_eq_getElem]
  have hop (j : Fin i.2.1.length) (k : Fin (i.2.1.get j).length) :
      GoodOp ((i.2.1.get j).get k) (rows j k) :=
    get_forall₂ (hj j).2.1 k.val k.isLt ((hlen j) ▸ k.isLt)
  have hstep (j : Fin i.2.1.length) := (padded_order (rows j) (cert j).1).mp
    (by rw [hor]; exact (hj j).2.2)
  refine ⟨⟨⟨hm, ?_, ?_, ?_⟩, h3⟩, ?_⟩
  · intro job hjob
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hjob
    exact (hj j).1
  · intro job hjob o ho
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hjob
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp ho
    intro hz
    have hmem := (hop j k).1
    change (rows j k).1 ∈ ((i.2.1.get j).get k).2 at hmem
    rw [hz] at hmem
    exact List.not_mem_nil hmem
  · intro job hjob o ho m hmem
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hjob
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp ho
    simpa only [hm] using (hop j k).2.1 m hmem
  let a (t : Operation i) := (rows t.1 t.2).1
  let s (t : Operation i) := (rows t.1 t.2).2.1
  have he (t : Operation i) : s t + opLength i t = (rows t.1 t.2).2.2 :=
    (hop t.1 t.2).2.2
  let C (j : Fin i.2.1.length) := (rows j (lastIndex _ (hj j).1)).2.2
  refine ⟨a, s, ⟨fun t => (hop t.1 t.2).1, ?_, ?_⟩, C, ?_, ?_⟩
  · rintro ⟨j, k⟩ ⟨j', k'⟩ hne hmachine hpos hpos'
    rw [he, he]
    change Precedes (rows j k) (rows j' k') ∨ Precedes (rows j' k') (rows j k)
    by_cases hjj : j = j'
    · subst j'
      have hkk : k ≠ k' := fun h => hne (by cases h; rfl)
      have hle (p : Fin (i.2.1.get j).length) :
          (rows j p).2.1 ≤ (rows j p).2.2 := by
        rw [← (hop j p).2.2]
        exact Nat.le_add_right _ _
      rcases lt_or_gt_of_ne hkk with h | h
      · exact Or.inl (ordered _ hle (hstep j).1 _ _ h)
      · exact Or.inr (ordered _ hle (hstep j).1 _ _ h)
    · have hmem (u : Fin i.2.1.length) (p : Fin (i.2.1.get u).length) :
          rows u p ∈ (cert u).2 := by rw [← hor]; exact List.mem_ofFn.mpr ⟨p, rfl⟩
      have hv : Compatible (rows j k) (rows j' k') := by
        rcases lt_or_gt_of_ne hjj with hh | hh
        · exact hcross (jv j) (jv j') hh _ (hmem j k) _ (hmem j' k')
        · exact compatible_symm (hcross (jv j') (jv j) hh _ (hmem j' k') _ (hmem j k))
      have h0 : (rows j k).2.1 ≠ (rows j k).2.2 := by
        change 0 < ((i.2.1.get j).get k).1 at hpos
        have h := (hop j k).2.2
        omega
      have h1 : (rows j' k').2.1 ≠ (rows j' k').2.2 := by
        change 0 < ((i.2.1.get j').get k').1 at hpos'
        have h := (hop j' k').2.2
        omega
      exact hv.resolve_left (fun h => h hmachine)
        |>.resolve_left h0 |>.resolve_left h1
  · intro j k l hkl
    rw [he]
    exact (hstep j).1 k l hkl
  · intro j k hk
    rw [he]
    change (rows j (lastIndex _ (hj j).1)).2.2 = _
    rw [lastIndex_eq (hj j).1 k hk]
  · have hcert : List.ofFn cert = v.1 := by
      apply List.ext_get
      · simpa using hjobs.length_eq
      · intro k hk hk'
        simp [cert, jv, List.get_eq_getElem]
    have hcs : (v.1.map Prod.fst).sum = ∑ j : Fin i.2.1.length, (cert j).1 := by
      rw [← hcert, List.map_ofFn, List.sum_ofFn]
      rfl
    have htotal : (∑ j, (cert j).1) ≤ i.2.2 := by
      rw [← hcs]
      omega
    exact (Finset.sum_le_sum (f := C) (g := fun j => (cert j).1)
      (fun j _ => (hstep j).2 _ (lastIndex_last (hj j).1))).trans htotal

private def certificateRows (i : MPMJobShopInstance) (a s : Operation i → ℕ)
    (j : Fin i.2.1.length) (k : Fin (i.2.1.get j).length) : Row :=
  (a ⟨j, k⟩, s ⟨j, k⟩, s ⟨j, k⟩ + opLength i ⟨j, k⟩)

private def certificate (i : MPMJobShopInstance) (a s : Operation i → ℕ)
    (C : Fin i.2.1.length → ℕ) : Witness :=
  (List.ofFn fun j => (C j, List.ofFn (certificateRows i a s j)), i.2.2 - ∑ j, C j)

private theorem complete {i : MPMJobShopInstance} (hw : WellFormed i)
    {a s : Operation i → ℕ} (hs : IsMPMJobShopSchedule i a s)
    {C : Fin i.2.1.length → ℕ}
    (hC : ∀ j (k : Fin (i.2.1.get j).length), k.val + 1 = (i.2.1.get j).length →
      C j = s ⟨j, k⟩ + opLength i ⟨j, k⟩)
    (hK : ∑ j, C j ≤ i.2.2) : GoodWitness i (certificate i a s C) := by
  obtain ⟨⟨hm, hne, _, hel⟩, h3⟩ := hw
  refine ⟨hm, h3, ?_, ?_, ?_⟩
  · apply List.forall₂_iff_get.mpr
    refine ⟨by simp [certificate], ?_⟩
    intro j hj hj'
    simp only [certificate, List.get_eq_getElem, List.getElem_ofFn]
    let q : Fin i.2.1.length := ⟨j, hj⟩
    refine ⟨hne _ (List.get_mem _ q), List.forall₂_iff_get.mpr ⟨by simp, ?_⟩, ?_⟩
    · intro k hk hk'
      simp only [List.get_eq_getElem, List.getElem_ofFn]
      let t : Operation i := ⟨q, ⟨k, hk⟩⟩
      have hbound := hel _ (List.get_mem _ q) _ (List.get_mem _ t.2)
      refine ⟨hs.1 t, ?_, rfl⟩
      change ∀ m ∈ ((i.2.1.get t.1).get t.2).2, 1 ≤ m ∧ m ≤ 3
      exact fun m h => ⟨(hbound m h).1, hm ▸ (hbound m h).2⟩
    · apply (padded_order (certificateRows i a s q) (C q)).mpr
      exact ⟨fun k l h => hs.2.2 q k l h, fun k h => (hC q k h).ge⟩
  · intro j k hlt
    let j' : Fin i.2.1.length := ⟨j.val, by simpa [certificate] using j.isLt⟩
    let k' : Fin i.2.1.length := ⟨k.val, by simpa [certificate] using k.isLt⟩
    have hget (l : Fin (certificate i a s C).1.length) :
        (certificate i a s C).1.get l =
          (C ⟨l.val, by simpa [certificate] using l.isLt⟩,
            List.ofFn (certificateRows i a s ⟨l.val, by simpa [certificate] using l.isLt⟩)) := by
      change (List.ofFn _)[l.val] = _
      rw [List.getElem_ofFn]
    rw [hget j, hget k]
    change ∀ r ∈ List.ofFn (certificateRows i a s j'),
      ∀ t ∈ List.ofFn (certificateRows i a s k'), Compatible r t
    intro r hr t ht
    obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨q, rfl⟩ := List.mem_ofFn.mp ht
    let u : Operation i := ⟨j', p⟩
    let v : Operation i := ⟨k', q⟩
    change Compatible (a u, s u, s u + opLength i u) (a v, s v, s v + opLength i v)
    by_cases he : a u = a v
    · by_cases hu : 0 < opLength i u
      · by_cases hv : 0 < opLength i v
        · have huv : u ≠ v := by
            intro h
            have hval : j.val = k.val := congrArg (fun t : Operation i => t.1.val) h
            exact hlt.ne (Fin.ext hval)
          exact Or.inr (Or.inr (Or.inr (hs.2.1 u v huv he hu hv)))
        · exact Or.inr (Or.inr (Or.inl (by simp [Nat.eq_zero_of_not_pos hv])))
      · exact Or.inr (Or.inl (by simp [Nat.eq_zero_of_not_pos hu]))
    · exact Or.inl he
  · simp [certificate, List.map_ofFn, List.sum_ofFn, Function.comp_def, Nat.add_sub_of_le hK]

private theorem count_bound {jobs : List Job} {x : Bits}
    (hd : bitDecode x = some jobs) (j : Fin jobs.length) : (jobs.get j).length ≤ x.length := by
  have hsum := sum_le_of_decode List.length (fun _ _ => decoded_list_length_le) hd
  apply le_trans _ hsum
  have hmem := List.get_mem jobs j
  generalize jobs.get j = job at hmem ⊢
  clear hsum hd j
  induction jobs with
  | nil => simp at hmem
  | cons a jobs ih =>
    rcases List.mem_cons.mp hmem with he | ht
    · subst a
      simp
    · simpa using (ih ht).trans (Nat.le_add_left (jobs.map List.length).sum a.length)

private theorem pair_length {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) : (bitEncode (a, b)).length =
      2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  rw [List.length_append, length_delimit]

private theorem list_length_bound {α : Type} [BitstringEncoding α] (xs : List α) (B : ℕ)
    (h : ∀ a ∈ xs, (bitEncode a).length ≤ B) :
    (bitEncode xs).length ≤ xs.length * (2 * B + 1) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    have ha := h a (List.mem_cons_self ..)
    have ht := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    change (delimit (bitEncode a) ++ bitEncode xs).length ≤ (xs.length + 1) * (2 * B + 1)
    simp only [List.length_append, length_delimit, Nat.add_mul, one_mul]
    omega

private noncomputable def certificatePolynomial : Polynomial ℕ :=
  Polynomial.C 1000 * (Polynomial.X + 1) ^ 2

private theorem certificate_bound {i : MPMJobShopInstance} {x : Bits}
    (hd : bitDecode x = some i) (hw : WellFormed i)
    {a s : Operation i → ℕ} (hs : IsMPMJobShopSchedule i a s)
    {C : Fin i.2.1.length → ℕ}
    (hC : ∀ j (k : Fin (i.2.1.get j).length), k.val + 1 = (i.2.1.get j).length →
      C j = s ⟨j, k⟩ + opLength i ⟨j, k⟩)
    (hK : ∑ j, C j ≤ i.2.2) :
    (bitEncode (certificate i a s C)).length ≤ certificatePolynomial.eval x.length := by
  obtain ⟨p, r, rfl, _, hr⟩ := decoded_pair_parts hd
  obtain ⟨q, d, rfl, hq, hd⟩ := decoded_pair_parts hr
  let x := delimit p ++ (delimit q ++ d)
  change _ ≤ certificatePolynomial.eval x.length
  have hdlen : d.length + 1 ≤ x.length := by simp [x]; omega
  have hqlen : q.length ≤ x.length := by simp [x]; omega
  have hsize : i.2.2.size ≤ x.length := by
    have hl := length_normalizeNat_le d
    rw [normalizeNat_eq_encode_decode, nat_of_decode hd, BinaryNatEncoding.length_encodeNat] at hl
    exact hl.trans hdlen
  let B := x.length + 2
  have hB : i.2.2.size ≤ B := hsize.trans (Nat.le_add_right _ _)
  have hCbound (j : Fin i.2.1.length) : C j ≤ i.2.2 :=
    (Finset.single_le_sum (fun k _ => Nat.zero_le (C k)) (Finset.mem_univ j)).trans hK
  have hend (j : Fin i.2.1.length) (k : Fin (i.2.1.get j).length) :
      (certificateRows i a s j k).2.2 ≤ i.2.2 := by
    let r := certificateRows i a s j
    have hn := hw.1.2.1 _ (List.get_mem _ j)
    let l := lastIndex (i.2.1.get j) hn
    have hl : C j = (r l).2.2 := hC j l (lastIndex_last hn)
    have hle (k) : (r k).2.1 ≤ (r k).2.2 := Nat.le_add_right _ _
    have hkl : k ≤ l := by
      have := lastIndex_last hn
      change k.val ≤ l.val
      omega
    apply le_trans _ (hCbound j)
    rw [hl]
    rcases lt_or_eq_of_le hkl with hlt | rfl
    · exact (ordered r hle (fun k l h => hs.2.2 j k l h) k l hlt).trans (hle l)
    · rfl
  have hrow (j : Fin i.2.1.length) (k : Fin (i.2.1.get j).length) :
      (bitEncode (certificateRows i a s j k)).length ≤ 5 * B + 2 := by
    let t : Operation i := ⟨j, k⟩
    have hm : a t ≤ 3 := by
      have hh := (hw.1.2.2.2 _ (List.get_mem _ j) _ (List.get_mem _ k) _ (hs.1 t)).2
      simpa only [hw.1.1] using hh
    have hma : (a t).size ≤ B :=
      (Nat.size_le_size hm).trans (show (3 : ℕ).size ≤ x.length + 2 from Nat.le_add_left 2 _)
    have he := hend j k
    change s t + opLength i t ≤ i.2.2 at he
    have hse : (s t).size ≤ B := (Nat.size_le_size (show s t ≤ i.2.2 by omega)).trans hB
    have hee := (Nat.size_le_size he).trans hB
    simp only [certificateRows, pair_length, BinaryNatEncoding.length_bitEncode]
    change 2 * (a t).size + 1 + (2 * (s t).size + 1 + (s t + opLength i t).size) ≤ _
    omega
  have hjob (j : Fin i.2.1.length) :
      (bitEncode ((C j, List.ofFn (certificateRows i a s j)) : JobWitness)).length ≤
        2 * B + 1 + x.length * (10 * B + 5) := by
    have hL := list_length_bound (List.ofFn (certificateRows i a s j)) (5 * B + 2)
      (fun r hr => by obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hr; exact hrow j k)
    have hJ := (count_bound hq j).trans hqlen
    have hCL := (Nat.size_le_size (hCbound j)).trans hB
    rw [List.length_ofFn] at hL
    have hMono := Nat.mul_le_mul_right (10 * B + 5) hJ
    rw [pair_length, BinaryNatEncoding.length_bitEncode]
    have hfactor : 2 * (5 * B + 2) + 1 = 10 * B + 5 := by omega
    rw [hfactor] at hL
    have hAllRows := hL.trans hMono
    omega
  have hAll := list_length_bound
    (List.ofFn fun j => ((C j, List.ofFn (certificateRows i a s j)) : JobWitness))
    (2 * B + 1 + x.length * (10 * B + 5))
    (fun r hr => by obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr; exact hjob j)
  have hAll' : (bitEncode
      (List.ofFn fun j => ((C j, List.ofFn (certificateRows i a s j)) : JobWitness))).length ≤
      3 * (2 * (2 * B + 1 + x.length * (10 * B + 5)) + 1) := by
    calc
      _ ≤ i.2.1.length * (2 * (2 * B + 1 + x.length * (10 * B + 5)) + 1) := by
        simpa only [List.length_ofFn] using hAll
      _ = _ := congrArg (· * _) hw.2
  have hslack := (Nat.size_le_size (Nat.sub_le i.2.2 (∑ j, C j))).trans hB
  simp only [certificate, pair_length, BinaryNatEncoding.length_bitEncode,
    certificatePolynomial, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  dsimp only [B] at hAll' hslack
  nlinarith

private theorem certificate_spec (x : Bits) :
    multiPurposeJobShopThreeJobsTotalCompletionDec x ↔
      ∃ w : Bits, w.length ≤ certificatePolynomial.eval x.length ∧ check x w := by
  classical
  cases hx : bitDecode (α := MPMJobShopInstance) x with
  | none => simp [multiPurposeJobShopThreeJobsTotalCompletionDec, check, hx]
  | some i =>
    simp only [multiPurposeJobShopThreeJobsTotalCompletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, a, s, hs, C, hC, hK⟩
      refine ⟨bitEncode (certificate i a s C), certificate_bound hx hw hs hC hK, ?_⟩
      exact (check_spec hx (bitDecode_bitEncode _)).mpr (complete hw hs hC hK)
    · rintro ⟨w, _, hc⟩
      cases hw : bitDecode (α := Witness) w with
      | none => simp [check, hx, hw] at hc
      | some v => exact sound ((check_spec hx hw).mp hc)

end Helpers

/-- **MULTIPURPOSE-MACHINE JOB SHOP `JMPM3|n=3|ΣC_i` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem multiPurposeJobShopThreeJobsTotalCompletion_mem_NP :
    multiPurposeJobShopThreeJobsTotalCompletionDec ∈ Cslib.Complexity.NP
    := by
  exact ⟨certificatePolynomial, fun q => check q.1 q.2, polyCheck, certificate_spec⟩

end MetaMathlibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobsTotalCompletion
