/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TardyTasksWithReleaseTimesDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.GetD

/-!
# Sequencing to minimize tardy tasks with release times belongs to NP

`tardyTasksWithReleaseTimes_mem_NP` uses a certificate that lists at most K exceptions
and records start and finish times for the other tasks. Those times are bounded by
the deadlines. The exceptions can run after all the recorded intervals.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TardyTasksWithReleaseTimes

-- The decoded predicate combinators and verifier packaging are adapted from the
-- ATLAS proof of NP membership for minimum-grid bus routing.
section Helpers

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.FramedCNF
open Cslib.Complexity.Karp SSVerify
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open IsPolyTime (combine)

private abbrev Bits := List Bool

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

-- These two specifications only constrain the machine on successfully parsed inputs.
private def Reads (f : α → β) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ s a, bitDecode s = some a → bitDecode (g s) = some (f a)

private def Checks (P : α → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ s a, bitDecode s = some a → (g s ↔ P a)

private theorem polySelf : IsPolyTime (fun x : Bits => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem self (α : Type) [BitstringEncoding α] : Reads (fun x : α => x) :=
  ⟨_, polySelf, fun _ _ h => h⟩

private theorem constant (b : β) : Reads (fun _ : α => b) :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode b⟩

private theorem Reads.fst {f : α → β × γ} (h : Reads f) : Reads (fun a => (f a).1) := by
  obtain ⟨g, hg, e⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun s a d => (decode_pair_fields (e s a d)).1⟩

private theorem Reads.snd {f : α → β × γ} (h : Reads f) : Reads (fun a => (f a).2) := by
  obtain ⟨g, hg, e⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun s a d => (decode_pair_fields (e s a d)).2⟩

private theorem Reads.comp {f : α → β} {g : β → γ} (hf : Reads f) (hg : Reads g) :
    Reads (fun a => g (f a)) := by
  obtain ⟨_, h, e⟩ := hf
  obtain ⟨_, k, d⟩ := hg
  exact ⟨_, h.comp k, fun s a ha => d _ _ (e s a ha)⟩

private theorem pack_decode {x y : Bits} {a : α} {b : β}
    (ha : bitDecode x = some a) (hb : bitDecode y = some b) :
    bitDecode (delimit x ++ y) = some (a, b) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
      | some u, some v => some (u, v)
      | _, _ => none) = _
  simp [undelimit_delimit, ha, hb]

variable {P Q : α → Prop}

private theorem Checks.and (h : Checks P) (k : Checks Q) : Checks (fun a => P a ∧ Q a) := by
  obtain ⟨_, hp, ep⟩ := h
  obtain ⟨_, hq, eq⟩ := k
  exact ⟨_, combine Bool.and hp hq, fun s a d => by simp [ep s a d, eq s a d]⟩

private theorem Checks.neg (h : Checks P) : Checks (fun a => ¬P a) := by
  obtain ⟨_, hp, ep⟩ := h
  exact ⟨_, polyNotB hp, fun s a d => by simp [← ep s a d]⟩

private theorem Checks.iff (h : Checks P) (e : ∀ a, P a ↔ Q a) : Checks Q := by
  obtain ⟨_, hp, ep⟩ := h
  exact ⟨_, hp, fun s a d => (ep s a d).trans (e a)⟩

private theorem Checks.imp (h : Checks P) (k : Checks Q) : Checks (fun a => P a → Q a) :=
  (h.and k.neg).neg.iff fun _ => by tauto

private theorem Checks.or (h : Checks P) (k : Checks Q) : Checks (fun a => P a ∨ Q a) :=
  (h.neg.imp k).iff fun _ => by tauto

private theorem Reads.all {l : α → List β} (hl : Reads l) {R : α → β → Prop}
    (h : Checks fun z : α × β => R z.1 z.2) : Checks fun a => ∀ b ∈ l a, R a b := by
  classical
  obtain ⟨g, hg, eg⟩ := hl
  obtain ⟨p, hp, ep⟩ := h
  let u := fun c x => p (delimit c ++ x)
  have hu : IsPolyTime fun s => u (firstFrame s) (afterFrame s) :=
    (polyPack polyFirstFrame polyAfterFrame).comp hp
  refine ⟨_, polyAllF hu polySelf hg, fun s a d => ?_⟩
  rw [allF_decode (Q := fun b => decide (R a b)) (eg s a d) (by
    intro x b hb
    exact Bool.eq_iff_iff.mpr ((ep _ _ (pack_decode d hb)).trans decide_eq_true_iff.symm))]
  simp

private theorem Reads.any {l : α → List β} (hl : Reads l) {R : α → β → Prop}
    (h : Checks fun z : α × β => R z.1 z.2) : Checks fun a => ∃ b ∈ l a, R a b :=
  (hl.all (R := fun a b => ¬ R a b) h.neg).neg.iff fun _ => by simp

private theorem nat_decode {s : Bits} {n : ℕ} (h : bitDecode s = some n) : decodeNat s = n :=
  Option.some.inj h

variable {f g k : α → ℕ}

private theorem Reads.eq (hf : Reads f) (hg : Reads g) : Checks fun a => f a = g a := by
  obtain ⟨_, h, e⟩ := hf
  obtain ⟨_, j, d⟩ := hg
  exact ⟨_, polyNatEq h j, fun s a ha => by simp [nat_decode (e s a ha), nat_decode (d s a ha)]⟩

private theorem Reads.lt (hf : Reads f) (hg : Reads g) : Checks fun a => f a < g a := by
  obtain ⟨_, h, e⟩ := hf
  obtain ⟨_, j, d⟩ := hg
  exact ⟨_, polyNatLt h j, fun s a ha => by simp [nat_decode (e s a ha), nat_decode (d s a ha)]⟩

private theorem Reads.add (hf : Reads f) (hg : Reads g) (hk : Reads k) :
    Checks fun a => f a + g a = k a := by
  obtain ⟨_, h, e⟩ := hf
  obtain ⟨_, j, d⟩ := hg
  obtain ⟨_, m, r⟩ := hk
  have hn := NormalizeMachine.isPolyTime_normalizeNat
  refine ⟨_, (polyPair (polyPack (m.comp hn) (polyPack (h.comp hn)
    ((j.comp hn).comp polyDelimit))) (polyConst [true, true])).comp isPolyTime_ssCheck,
    fun s a ha => ?_⟩
  simp only [Function.comp_apply, normalizeNat_eq_encode_decode, nat_decode (e s a ha),
    nat_decode (d s a ha), nat_decode (r s a ha)]
  have he := ssCheck_encode [f a, g a] (k a) [true, true]
  simpa [encodeSS, pick] using he

private theorem Reads.every {l : α → List β} (hl : Reads l)
    {R : α × β → Prop} (h : Checks R) :
    Checks fun a => ∀ b ∈ l a, R (a, b) :=
  hl.all (R := fun a b => R (a, b)) h

private theorem Reads.someMem {l : α → List β} (hl : Reads l)
    {R : α × β → Prop} (h : Checks R) :
    Checks fun a => ∃ b ∈ l a, R (a, b) :=
  hl.any (R := fun a b => R (a, b)) h

private theorem Reads.up {f : α → β} (h : Reads f) (γ : Type) [BitstringEncoding γ] :
    Reads fun z : α × γ => f z.1 := (self _).fst.comp h

private theorem Reads.mem {l : α → List ℕ} (hf : Reads f) (hl : Reads l) :
    Checks fun a => f a ∈ l a :=
  (hl.someMem ((hf.up ℕ).eq (self _).snd)).iff fun _ => by simp

private theorem Reads.le (hf : Reads f) (hg : Reads g) : Checks fun a => f a ≤ g a :=
  (hg.lt hf).neg.iff fun _ => not_lt

private theorem Reads.ltLength {l : α → List β} (hf : Reads f) (hl : Reads l) :
    Checks fun a => f a < (l a).length := by
  obtain ⟨_, h, e⟩ := hf
  obtain ⟨_, j, d⟩ := hl
  exact ⟨_, polyFrameLt h j, fun s a ha => by
    simp [frameLt_decode (d s a ha), nat_decode (e s a ha)]⟩

private theorem Reads.leLength {l : α → List β} (hf : Reads f) (hl : Reads l) :
    Checks fun a => f a ≤ (l a).length := by
  have he : Checks fun a => (l a).length = f a := by
    obtain ⟨_, h, e⟩ := hf
    obtain ⟨_, j, d⟩ := hl
    exact ⟨_, polyFrameCountEq h j, fun s a ha => by
      simp [frameCountEq_decode (d s a ha), nat_decode (e s a ha)]⟩
  exact ((hf.ltLength hl).or he).iff fun _ => by omega

private theorem Reads.get {l : α → List β} (hl : Reads l) (hf : Reads f) (b : β) :
    Reads fun a => (l a).getD (f a) b := by
  obtain ⟨u, h, e⟩ := hf
  obtain ⟨v, j, d⟩ := hl
  refine ⟨_, polyIte (polyFrameLt h j) (polyFrameAt h j) (polyConst (bitEncode b)),
    fun s a ha => ?_⟩
  have he := nat_decode (e s a ha)
  dsimp only
  rw [frameLt_decode (d s a ha), ← he]
  by_cases ht : decodeNat (u s) < (l a).length
  · rw [ite_eq_left (decide_eq_true ht), List.getD_eq_getElem _ _ ht]
    exact frameAt_decode (d s a ha) ht
  · simp [ht, List.getD]

private abbrev Inst := TardyTasksWithReleaseTimesInstance
private abbrev Job := ℕ × ℕ × ℕ
private abbrev Cert := List ℕ × List ℕ × List ℕ × List ℕ

-- The first list contains zero and is closed under successors below the task count.
-- Thus checking all its entries visits every task, even on an untrusted certificate.
private def Good (i : Inst) (c : Cert) : Prop :=
  let (ids, late, s, e) := c
  WellFormed i ∧ late.length ≤ i.2 ∧ 0 ∈ ids ∧
    (∀ j ∈ ids, j < i.1.length → ∃ k ∈ ids, j + 1 = k) ∧
    (∀ j ∈ ids, j < i.1.length → j ∉ late →
      let a := i.1.getD j (0, 0, 0)
      a.2.1 ≤ s.getD j 0 ∧ s.getD j 0 + a.1 = e.getD j 0 ∧ e.getD j 0 ≤ a.2.2 ∧
      ∀ k ∈ ids, k < i.1.length → k ∉ late → j ≠ k →
        e.getD j 0 ≤ s.getD k 0 ∨ e.getD k 0 ≤ s.getD j 0)

private theorem checkGood : Checks fun z : Inst × Cert => Good z.1 z.2 := by
  have z := self (Inst × Cert)
  have jobs := z.fst.fst
  have bound := z.fst.snd
  have ids := z.snd.fst
  have late := z.snd.snd.fst
  have s := z.snd.snd.snd.fst
  have e := z.snd.snd.snd.snd
  have a := (self ((Inst × Cert) × Job)).snd
  have wf : Checks fun z : Inst × Cert => WellFormed z.1 :=
    (jobs.every (((constant 0).lt a.fst).and ((constant 0).lt a.snd.snd))).and
      (((constant 0).lt bound).and (bound.leLength jobs))
  have j := (self ((Inst × Cert) × ℕ)).snd
  have k := (self (((Inst × Cert) × ℕ) × ℕ)).snd
  have valid := j.ltLength (jobs.up ℕ)
  have early := (j.mem (late.up ℕ)).neg
  have job := (jobs.up ℕ).get j (0, 0, 0)
  have sj := (s.up ℕ).get j 0
  have ej := (e.up ℕ).get j 0
  have sk := ((s.up ℕ).up ℕ).get k 0
  have ek := ((e.up ℕ).up ℕ).get k 0
  have sep := (ids.up ℕ).every ((k.ltLength ((jobs.up ℕ).up ℕ)).imp
    ((k.mem ((late.up ℕ).up ℕ)).neg.imp (((j.up ℕ).eq k).neg.imp
      (((ej.up ℕ).le sk).or (ek.le (sj.up ℕ))))))
  have rows := ids.every (valid.imp (early.imp ((job.snd.fst.le sj).and
    ((sj.add job.fst ej).and ((ej.le job.snd.snd).and sep)))))
  have closed := ids.every (valid.imp ((ids.up ℕ).someMem ((j.up ℕ).add (constant 1) k)))
  exact wf.and (((bound.ltLength late).neg.iff fun _ => not_lt).and
    (((constant 0).mem ids).and (closed.and rows)))

private theorem polyRaw : IsPolyTime (fun q : Bits × Bits => delimit q.1 ++ q.2) := by
  have happ : IsPolyTime (fun q : Bits × Bits => q.1 ++ q.2) := by
    apply polyEncoded (polyField true true)
    rintro ⟨x, y⟩
    change field _ _ (delimit (bitEncode x) ++ bitEncode y) = bitEncode (x ++ y)
    simp [field_delimit, Cslib.Complexity.DenseSAT.Converter.bitEncode_list,
      Cslib.Complexity.DenseSAT.Converter.encSnd]
  exact polyDelimit.map_fst.comp happ

private theorem polyDecodableInput : PolyDecodable (Inst × Cert) := by
  have n := polyDecodable_nat
  have l := polyDecodable_list n
  exact polyDecodable_prod
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod n (polyDecodable_prod n n))) n)
    (polyDecodable_prod l (polyDecodable_prod l (polyDecodable_prod l l)))

private theorem verifier_exists : ∃ R : Bits × Bits → Bool, IsPolyTime R ∧
    ∀ x c, R (x, c) = true ↔ ∃ i k, bitDecode x = some i ∧ bitDecode c = some k ∧ Good i k := by
  obtain ⟨g, hg, eg⟩ := checkGood
  have hv : IsPolyTime fun s : Bits =>
      (bitDecode (α := Inst × Cert) s).isSome && g s :=
    combine Bool.and (polyDecodableInput _ polySelf) hg
  refine ⟨fun q => (bitDecode (α := Inst × Cert) (delimit q.1 ++ q.2)).isSome &&
    g (delimit q.1 ++ q.2), polyRaw.comp hv,
    fun x c => ⟨fun h => ?_, fun ⟨i, k, hi, hk, hg⟩ => ?_⟩⟩
  · rw [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨⟨i, k⟩, hz⟩ := Option.isSome_iff_exists.mp h1
    obtain ⟨px, r, he, hi, hk⟩ := decoded_pair_parts hz
    have hx := congrArg undelimit he
    simp only [undelimit_delimit, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    exact ⟨i, k, hi, hk, (eg _ _ hz).mp h2⟩
  · have hz := pack_decode hi hk
    simp only [hz, Option.isSome_some, Bool.true_and]
    exact (eg _ _ hz).mpr hg

private theorem job_get (i : Inst) (j : Task i) :
    i.1.getD j.val (0, 0, 0) = (taskLength i j, releaseTime i j, deadline i j) := by
  rw [List.getD_eq_getElem _ _ j.isLt]
  rfl

private theorem sound {i : Inst} {c : Cert} (h : Good i c) :
    WellFormed i ∧ TardyTasksWithReleaseTimesFeasible i := by
  obtain ⟨ids, late, s, e⟩ := c
  obtain ⟨hw, hl, hz, hc, hr⟩ := h
  have cover (n : ℕ) (hn : n ≤ i.1.length) : n ∈ ids := by
    induction n with
    | zero => exact hz
    | succ n ih =>
      obtain ⟨k, hk, rfl⟩ := hc n (ih (by omega)) hn
      exact hk
  have row (j : Task i) (hj : j.val ∉ late) := hr j.val (cover _ j.isLt.le) j.isLt hj
  have pos (j : Task i) : 0 < taskLength i j := (hw.1 _ (List.get_mem i.1 j)).1
  -- Reserve a slot of width B for each exception, after all deadlines and releases.
  let B := Finset.univ.sup fun j : Task i => deadline i j + releaseTime i j + taskLength i j
  have big (j : Task i) : deadline i j + releaseTime i j + taskLength i j ≤ B :=
    Finset.le_sup (f := fun j => deadline i j + releaseTime i j + taskLength i j)
      (Finset.mem_univ j)
  let σ (j : Task i) := if j.val ∈ late then B + j.val * B else s.getD j.val 0
  have early (j : Task i) (hj : j.val ∉ late) :
      releaseTime i j ≤ σ j ∧ σ j + taskLength i j = e.getD j.val 0 ∧
      e.getD j.val 0 ≤ deadline i j := by
    have r := row j hj
    rw [job_get i j] at r
    rw [show σ j = s.getD j.val 0 from ite_eq_right hj]
    exact ⟨r.1, r.2.1, r.2.2.1⟩
  have before (j k : Task i) (hj : j.val ∉ late) (hk : k.val ∈ late) :
      σ j + taskLength i j ≤ σ k := by
    obtain ⟨-, he, hd⟩ := early j hj
    rw [he, show σ k = B + k.val * B from ite_eq_left hk]
    have := big j
    omega
  have slots (j k : Task i) (hj : j.val ∈ late) (hk : k.val ∈ late) (hlt : j.val < k.val) :
      σ j + taskLength i j ≤ σ k := by
    simp only [σ, ite_eq_left hj, ite_eq_left hk]
    have hm := Nat.mul_le_mul_right B (show j.val + 1 ≤ k.val from hlt)
    rw [Nat.add_mul, one_mul] at hm
    have := big j
    omega
  have sep (j k : Task i) (hne : j ≠ k) :
      σ j + taskLength i j ≤ σ k ∨ σ k + taskLength i k ≤ σ j := by
    have hval : j.val ≠ k.val := fun he => hne (Fin.ext he)
    by_cases hj : j.val ∈ late <;> by_cases hk : k.val ∈ late
    · rcases lt_or_gt_of_ne hval with hlt | hlt
      · exact .inl (slots j k hj hk hlt)
      · exact .inr (slots k j hk hj hlt)
    · exact .inr (before k j hk hj)
    · exact .inl (before j k hj hk)
    · rw [(early j hj).2.1, (early k hk).2.1]
      simp only [σ, ite_eq_right hj, ite_eq_right hk]
      exact (row j hj).2.2.2 _ (cover _ k.isLt.le) k.isLt hk hval
  refine ⟨hw, σ, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro j k he
    by_contra hn
    have := sep j k hn
    have := pos j
    have := pos k
    omega
  · intro j k hlt
    have hn : k ≠ j := fun he => (ne_of_lt hlt) (congrArg σ he)
    rcases sep k j hn with hkj | hjk
    · exact hkj
    · omega
  · intro j
    by_cases hj : j.val ∈ late
    · rw [show σ j = B + j.val * B from ite_eq_left hj]
      have := big j
      omega
    exact (early j hj).1
  · refine le_trans ?_ ((List.toFinset_card_le ..).trans hl)
    apply Finset.card_le_card_of_injOn Fin.val
    · intro j hj
      apply List.mem_toFinset.mpr
      by_contra hn
      obtain ⟨-, he, hd⟩ := early j hn
      exact (Nat.not_lt_of_ge (he.le.trans hd)) (Finset.mem_filter.mp hj).2
    · exact fun _ _ _ _ he => Fin.ext he

private theorem deadline_size {x : Bits} {i : Inst} (hx : bitDecode x = some i) (j : Task i) :
    (deadline i j).size ≤ x.length + 1 := by
  obtain ⟨p, r, he, hp, -⟩ := decoded_pair_parts (a := i.1) (b := i.2) hx
  let width (a : Job) := a.2.2.size - 1
  have hb : (i.1.map width).sum ≤ p.length := by
    apply sum_le_of_decode width _ hp
    rintro b ⟨l, u, d⟩ h
    obtain ⟨_, _, rfl, -, h'⟩ := decoded_pair_parts h
    obtain ⟨_, q, rfl, -, hq⟩ := decoded_pair_parts h'
    have hd : d.size ≤ q.length + 1 := by
      rw [← nat_decode hq, ← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
      exact length_normalizeNat_le q
    simp only [width, List.length_append]
    omega
  have ht : (deadline i j).size - 1 ≤ p.length :=
    (List.le_sum_of_mem (List.mem_map_of_mem (f := width) (List.get_mem i.1 j))).trans hb
  rw [he, List.length_append, length_delimit]
  omega

private theorem table_get {n : ℕ} (u : Fin n → ℕ) (j : Fin n) :
    (List.ofFn u).getD j.val 0 = u j := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem complete {x : Bits} {i : Inst} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : TardyTasksWithReleaseTimesFeasible i) :
    ∃ c, Good i c ∧ (bitEncode c).length ≤ 32 * (x.length + 1) ^ 2 := by
  obtain ⟨σ, hs, hr, ht⟩ := hf
  let bad := Finset.univ.filter fun j => deadline i j < σ j + taskLength i j
  let late := bad.toList.map Fin.val
  have mem (j : Task i) : j.val ∈ late ↔ deadline i j < σ j + taskLength i j := by
    simp [late, bad, Fin.val_inj]
  have hl : late.length ≤ i.2 := by simpa [late, bad] using ht
  let s (j : Task i) := min (σ j) (deadline i j)
  let e (j : Task i) := min (σ j + taskLength i j) (deadline i j)
  have ontime (j : Task i) (hj : j.val ∉ late) :
      s j = σ j ∧ e j = σ j + taskLength i j ∧ σ j + taskLength i j ≤ deadline i j := by
    have hd := Nat.le_of_not_gt (mt (mem j).mpr hj)
    exact ⟨min_eq_left (by omega), min_eq_left hd, hd⟩
  let ids := List.range (i.1.length + 1)
  refine ⟨(ids, late, List.ofFn s, List.ofFn e), ?_, ?_⟩
  · refine ⟨hw, hl, by simp [ids], ?_, ?_⟩
    · exact fun j _ hj => ⟨j + 1, List.mem_range.mpr (by omega), rfl⟩
    intro n _ hn hgood
    let j : Task i := ⟨n, hn⟩
    obtain ⟨sj, ej, dj⟩ := ontime j hgood
    have gj : i.1.getD n (0, 0, 0) = (taskLength i j, releaseTime i j, deadline i j) :=
      job_get i j
    have ts : (List.ofFn s).getD n 0 = σ j := (table_get s j).trans sj
    have te : (List.ofFn e).getD n 0 = σ j + taskLength i j := (table_get e j).trans ej
    simp only [gj, ts, te]
    refine ⟨hr j, by trivial, dj, ?_⟩
    intro m _ hm hother hne
    let k : Task i := ⟨m, hm⟩
    obtain ⟨sk, ek, -⟩ := ontime k hother
    rw [show (List.ofFn s).getD m 0 = σ k from (table_get s k).trans sk,
      show (List.ofFn e).getD m 0 = σ k + taskLength i k from (table_get e k).trans ek]
    have hdiff : σ j ≠ σ k := fun he => hne (congrArg Fin.val (hs.1 he))
    rcases lt_or_gt_of_ne hdiff with hlt | hlt
    · exact .inl (hs.2 k j hlt)
    · exact .inr (hs.2 j k hlt)
  · have hn := decoded_fst_list_length_le (as := i.1) (b := i.2) hx
    have bound (l : List ℕ) (h : l.length ≤ x.length + 1)
        (hb : ∀ a ∈ l, a.size ≤ x.length + 1) :
        (bitEncode l).length ≤ 3 * (x.length + 1) ^ 2 := by
      refine (list_nat_encode_length_le _ _ hb).trans ?_
      rw [pow_two, ← mul_assoc, mul_comm (3 * _)]
      exact Nat.mul_le_mul h (by omega)
    have hi := bound ids (by simpa [ids] using hn) (by
      intro a ha
      have := List.mem_range.mp ha
      exact Nat.size_le.mpr (lt_trans (by omega : a < x.length + 1) Nat.lt_two_pow_self))
    have hb := bound late (by have := hw.2.2; omega) (by
      intro a ha
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.size_le.mpr (lt_trans (by have := j.isLt; omega : j.val < x.length + 1)
        Nat.lt_two_pow_self))
    have tbl (u : Task i → ℕ) (hu : ∀ j, u j ≤ deadline i j) :=
      bound (List.ofFn u) (by rw [List.length_ofFn]; omega) (by
        intro a ha
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
        exact (Nat.size_le_size (hu j)).trans (deadline_size hx j))
    have h₁ := tbl s (fun _ => min_le_right ..)
    have h₂ := tbl e (fun _ => min_le_right ..)
    change (delimit (bitEncode ids) ++ (delimit (bitEncode late) ++
      (delimit (bitEncode (List.ofFn s)) ++ bitEncode (List.ofFn e)))).length ≤ _
    simp only [List.length_append, length_delimit]
    have : 1 ≤ (x.length + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega

end Helpers

open BitstringEncoding in
/-- **SEQUENCING TO MINIMIZE TARDY TASKS WITH RELEASE TIMES belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem tardyTasksWithReleaseTimes_mem_NP :
    tardyTasksWithReleaseTimesDec ∈ Cslib.Complexity.NP
    := by
  obtain ⟨V, hV, eV⟩ := verifier_exists
  refine ⟨Polynomial.C 32 * (Polynomial.X + 1) ^ 2, V, hV, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · cases hd : bitDecode (α := TardyTasksWithReleaseTimesInstance) x with
    | none => simp [tardyTasksWithReleaseTimesDec, hd] at hx
    | some i =>
      simp only [tardyTasksWithReleaseTimesDec, hd, decide_eq_true_eq] at hx
      obtain ⟨c, hc, hl⟩ := complete hd hx.1 hx.2
      refine ⟨bitEncode c, ?_, (eV _ _).mpr ⟨_, _, hd, bitDecode_bitEncode _, hc⟩⟩
      simpa using hl
  · rintro ⟨w, -, hw⟩
    obtain ⟨i, c, hi, -, hg⟩ := (eV _ _).mp hw
    simp [tardyTasksWithReleaseTimesDec, hi, sound hg]

end MetaMathlibExt.Complexity.NPComplete.TardyTasksWithReleaseTimes
