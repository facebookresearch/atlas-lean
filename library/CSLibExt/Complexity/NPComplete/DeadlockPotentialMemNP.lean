/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DeadlockPotentialDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin

/-!
# DEADLOCK POTENTIAL belongs to NP

The certificate records the extended schedule and a run of each process alone. A trace gives
process counts and resource usages after each prefix. Local checks compare consecutive rows;
writing an allocation as a pair of naturals lets us check the update without signed arithmetic.
We also check that a supplied index list covers each loop, so no binary input number is used
as an unbounded loop counter. The checks below work on every successful decoding, not just the
canonical encoding. Malformed inputs and certificates are rejected separately.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DeadlockPotential

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool
private abbrev Instance := DeadlockPotentialInstance

/-! ### Polynomial-time operations on possibly noncanonical encodings -/

section

variable {Γ α β : Type} [BitstringEncoding Γ] [BitstringEncoding α] [BitstringEncoding β]

-- A reader need only return *some* representation of its answer. A test must agree on all
-- representations. This allows the inner check of a loop to read its context as a pair.
private def Readable (f : Γ → α) : Prop :=
  ∃ F : Bits → Bits, IsPolyTime F ∧ ∀ s x, bitDecode s = some x → bitDecode (F s) = some (f x)

private def Test (P : Γ → Prop) : Prop :=
  ∃ F : Bits → Bool, IsPolyTime F ∧ ∀ s x, bitDecode s = some x → (F s = true ↔ P x)

private theorem pack_decode {s t : Bits} {a : α} {b : β} (hs : bitDecode s = some a)
    (ht : bitDecode t = some b) : bitDecode (delimit s ++ t) = some (a, b) := by
  change (match undelimit (delimit s ++ t) with
    | none => none
    | some (u, v) => match bitDecode (α := α) u, bitDecode (α := β) v with
      | some x, some y => some (x, y)
      | _, _ => none) = _
  simp [undelimit_delimit, hs, ht]

private theorem Readable.input : Readable (fun x : Γ => x) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

private theorem Readable.const (a : α) : Readable (fun _ : Γ => a) :=
  ⟨_, polyConst (bitEncode a), fun _ _ _ => bitDecode_bitEncode a⟩

private theorem Readable.fst {f : Γ → α × β} (hf : Readable f) : Readable fun x => (f x).1 := by
  obtain ⟨F, hF, h⟩ := hf
  exact ⟨_, hF.comp polyFirstFrame, fun s x hs => (decode_pair_fields (h s x hs)).1⟩

private theorem Readable.snd {f : Γ → α × β} (hf : Readable f) : Readable fun x => (f x).2 := by
  obtain ⟨F, hF, h⟩ := hf
  exact ⟨_, hF.comp polyAfterFrame, fun s x hs => (decode_pair_fields (h s x hs)).2⟩

private theorem Readable.lift {f : Γ → α} (hf : Readable f) :
    Readable fun x : Γ × β => f x.1 := by
  obtain ⟨F, hF, h⟩ := hf
  exact ⟨_, polyFirstFrame.comp hF, fun s x hs => h _ _ (decode_pair_fields hs).1⟩

private theorem Readable.get {f : Γ → List α} {j : Γ → ℕ} (hf : Readable f) (hj : Readable j)
    (d : α) : Readable fun x => (f x).getD (j x) d := by
  obtain ⟨F, hF, h⟩ := hf
  obtain ⟨J, hJ, hj⟩ := hj
  refine ⟨_, polyIte (polyFrameLt hJ hF) (polyFrameAt hJ hF) (polyConst (bitEncode d)), ?_⟩
  intro s x hs
  have he : decodeNat (J s) = j x := Option.some.inj (hj s x hs)
  dsimp only
  rw [frameLt_decode (h s x hs), ← he]
  by_cases hj' : decodeNat (J s) < (f x).length
  · simp only [hj', decide_true, ↓reduceIte, List.getD_eq_getElem _ _ hj']
    exact frameAt_decode (h s x hs) hj'
  · simp [hj']

-- The PARTITION reduction emits the sum as the target of its SUBSET-SUM instance.
private theorem Readable.sum {f : Γ → List ℕ} (hf : Readable f) :
    Readable fun x => (f x).sum := by
  obtain ⟨F, hF, h⟩ := hf
  refine ⟨_, (hF.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp
    polyFirstFrame, ?_⟩
  intro s x hs
  simp only [Function.comp_apply, Partition.reduceToSubsetSum, h s x hs,
    Cslib.Complexity.Karp.encodeSS, firstFrame_delimit]
  exact bitDecode_bitEncode _

private theorem Readable.add {f g : Γ → ℕ} (hf : Readable f) (hg : Readable g) :
    Readable fun x => f x + g x := by
  obtain ⟨F, hF, h⟩ := hf
  obtain ⟨G, hG, k⟩ := hg
  have hp : Readable fun x => [f x, g x] := by
    refine ⟨_, polyPack hF (hG.comp polyDelimit), ?_⟩
    intro s x hs
    have he : delimit (F s) ++ delimit (G s) = ([F s, G s].map delimit).flatten := by simp
    rw [Function.comp_apply, he, decode_list_nat, undelimitBlocks_flatten_delimit]
    simp [show decodeNat (F s) = f x from Option.some.inj (h s x hs),
      show decodeNat (G s) = g x from Option.some.inj (k s x hs)]
  simpa using hp.sum

private theorem Readable.len {f : Γ → List α} (hf : Readable f) :
    Readable fun x => (f x).length := by
  obtain ⟨F, hF, h⟩ := hf
  have hp : Readable fun x => List.replicate (f x).length (1 : ℕ) := by
    have hm : IsPolyTime (marks (delimit (bitEncode (1 : ℕ)))) := polyBlocks _ _ _
    refine ⟨_, hF.comp hm, ?_⟩
    intro s x hs
    have hx := h s x hs
    change (undelimitBlocks (F s)).bind (List.mapM bitDecode) = some (f x) at hx
    obtain ⟨bs, hb, he⟩ := Option.bind_eq_some_iff.mp hx
    dsimp only
    rw [Function.comp_apply, blocks_decode_sound hb, marks_frames,
      length_eq_of_mapM_eq_some _ he]
    have he' : (List.replicate bs.length (delimit (bitEncode (1 : ℕ)))).flatten =
        bitEncode (List.replicate bs.length (1 : ℕ)) := by
      change _ = (((List.replicate bs.length (1 : ℕ)).map bitEncode).map delimit).flatten
      simp
    rw [he', bitDecode_bitEncode]
  simpa [List.sum_replicate] using hp.sum

variable {P Q : Γ → Prop} {f g : Γ → ℕ}

private theorem Test.eq (hf : Readable f) (hg : Readable g) : Test fun x => f x = g x := by
  obtain ⟨F, hF, h⟩ := hf
  obtain ⟨G, hG, k⟩ := hg
  refine ⟨_, polyNatEq hF hG, fun s x hs => ?_⟩
  rw [decide_eq_true_eq, show decodeNat (F s) = f x from Option.some.inj (h s x hs),
    show decodeNat (G s) = g x from Option.some.inj (k s x hs)]

private theorem Test.lt (hf : Readable f) (hg : Readable g) : Test fun x => f x < g x := by
  obtain ⟨F, hF, h⟩ := hf
  obtain ⟨G, hG, k⟩ := hg
  refine ⟨_, polyNatLt hF hG, fun s x hs => ?_⟩
  rw [decide_eq_true_eq, show decodeNat (F s) = f x from Option.some.inj (h s x hs),
    show decodeNat (G s) = g x from Option.some.inj (k s x hs)]

private theorem Test.not (hp : Test P) : Test fun x => ¬ P x := by
  obtain ⟨F, hF, h⟩ := hp
  exact ⟨_, polyNotB hF, fun s x hs => by simp [← h s x hs]⟩

private theorem Test.le (hf : Readable f) (hg : Readable g) : Test fun x => f x ≤ g x := by
  simpa only [not_lt] using (Test.lt hg hf).not

private theorem Test.and (hp : Test P) (hq : Test Q) : Test fun x => P x ∧ Q x := by
  obtain ⟨F, hF, h⟩ := hp
  obtain ⟨G, hG, k⟩ := hq
  exact ⟨_, combine Bool.and hF hG, fun s x hs => by rw [Bool.and_eq_true, h s x hs, k s x hs]⟩

private theorem Test.imp (hp : Test P) (hq : Test Q) : Test fun x => P x → Q x := by
  classical
  simpa only [not_and, not_not] using (hp.and hq.not).not

private theorem Test.all {l : Γ → List α} {R : Γ → α → Prop} (hl : Readable l)
    (hr : Test fun x : Γ × α => R x.1 x.2) : Test fun x => ∀ a ∈ l x, R x a := by
  classical
  obtain ⟨L, hL, h⟩ := hl
  obtain ⟨F, hF, k⟩ := hr
  have hi : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAllF (P := fun c b => F (delimit c ++ b))
    ((polyPack polyFirstFrame polyAfterFrame).comp hF) hi hL, ?_⟩
  intro s x hs
  rw [allF_decode (Q := fun a => decide (R x a)) (h s x hs) (fun b a hb => by
    rw [Bool.eq_iff_iff, k _ _ (pack_decode hs hb), decide_eq_true_eq])]
  simp

private theorem Test.ex {l : Γ → List α} {R : Γ → α → Prop} (hl : Readable l)
    (hr : Test fun x : Γ × α => R x.1 x.2) : Test fun x => ∃ a ∈ l x, R x a := by
  classical
  simpa only [not_forall, not_not, exists_prop] using
    (Test.all (R := fun x a => ¬ R x a) hl hr.not).not

private theorem Test.mem {l : Γ → List ℕ} (hf : Readable f) (hl : Readable l) :
    Test fun x => f x ∈ l x := by
  simpa only [exists_eq_right] using
    Test.ex (R := fun x a => a = f x) hl (Test.eq Readable.input.snd hf.lift)

end

/-! ### The certificate checks -/

-- Check coverage too: a maliciously short list must not skip a universal obligation.
private def Every (D : List ℕ) (n : ℕ) (P : ℕ → Prop) : Prop :=
  (∀ k ≤ n, k ∈ D) ∧ ∀ k < n, P k

private theorem every_iff (D : List ℕ) (n : ℕ) (P : ℕ → Prop) :
    Every D n P ↔ 0 ∈ D ∧ ∀ k ∈ D, k < n → k + 1 ∈ D ∧ P k := by
  constructor
  · rintro ⟨hc, hp⟩
    exact ⟨hc 0 (by omega), fun k _ hk => ⟨hc _ hk, hp k hk⟩⟩
  · rintro ⟨hz, hs⟩
    have hc : ∀ k ≤ n, k ∈ D := by
      intro k hk
      induction k with
      | zero => exact hz
      | succ k ih => exact (hs k (ih (by omega)) hk).1
    exact ⟨hc, fun k hk => (hs k (hc k hk.le) hk).2⟩

private abbrev Run := List ℕ × List (List ℕ × List ℕ)
private abbrev Certificate := List ℕ × Run × List Run

private def countAt (r : Run) (t p : ℕ) := (r.2.getD t ([], [])).1.getD p 0
private def loadAt (r : Run) (t j : ℕ) := (r.2.getD t ([], [])).2.getD j 0
private def entry (i : Instance) (p k j : ℕ) := ((i.2.1.getD p []).getD k []).getD j (0, 0)

private def Counts (D : List ℕ) (i : Instance) (r : Run) : Prop :=
  (∀ p ∈ r.1, p < numProcesses i) ∧
  Every D (numProcesses i) fun p =>
    countAt r 0 p = 0 ∧ countAt r r.1.length p ≤ procLength i p ∧
    Every D r.1.length fun t =>
      (r.1.getD t 0 = p → countAt r (t + 1) p = countAt r t p + 1) ∧
      (r.1.getD t 0 ≠ p → countAt r (t + 1) p = countAt r t p)

private def Loads (D : List ℕ) (i : Instance) (r : Run) : Prop :=
  Every D (numResources i) fun j =>
    loadAt r 0 j = 0 ∧ Every D r.1.length fun t =>
      let p := r.1.getD t 0
      let e := entry i p (countAt r t p) j
      loadAt r (t + 1) j ≤ i.1.getD j 0 ∧
        loadAt r (t + 1) j + e.2 = loadAt r t j + e.1

private def Blocked (D : List ℕ) (i : Instance) (r : Run) : Prop :=
  (∃ p ∈ D, p < numProcesses i ∧ countAt r r.1.length p < procLength i p) ∧
  Every D (numProcesses i) fun p => countAt r r.1.length p < procLength i p →
    ∃ j ∈ D, j < numResources i ∧
      let e := entry i p (countAt r r.1.length p) j
      i.1.getD j 0 + e.2 < loadAt r r.1.length j + e.1

private def Check (i : Instance) (c : Certificate) : Prop :=
  let D := c.1
  let r := c.2.1
  (∀ proc ∈ i.2.1, ∀ v ∈ proc, v.length = numResources i) ∧
  (Every D (numProcesses i) fun p =>
    let solo := c.2.2.getD p ([], [])
    (solo.1.length = procLength i p ∧ ∀ q ∈ solo.1, q = p) ∧
      Counts D i solo ∧ Loads D i solo) ∧
  i.2.2.length ≤ r.1.length ∧
  (Every D i.2.2.length fun t => i.2.2.getD t 0 = r.1.getD t 0) ∧
  Counts D i r ∧ Loads D i r ∧ Blocked D i r

section

variable {Γ : Type} [BitstringEncoding Γ] {d : Γ → List ℕ} {i : Γ → Instance} {r : Γ → Run}
  {t p j : Γ → ℕ}

private theorem Test.every {P : Γ → ℕ → Prop} (hd : Readable d) (ht : Readable t)
    (hp : Test fun x : Γ × ℕ => P x.1 x.2) : Test fun x => Every (d x) (t x) (P x) := by
  simp only [every_iff]
  have u : Readable (fun x : Γ × ℕ => x.2) := Readable.input.snd
  exact (Test.mem (.const 0) hd).and (Test.all hd ((Test.lt u ht.lift).imp
    ((Test.mem (u.add (.const 1)) hd.lift).and hp)))

private theorem Readable.count (hr : Readable r) (ht : Readable t) (hp : Readable p) :
    Readable fun x => countAt (r x) (t x) (p x) :=
  (hr.snd.get ht ([], [])).fst.get hp 0

private theorem Readable.load (hr : Readable r) (ht : Readable t) (hj : Readable j) :
    Readable fun x => loadAt (r x) (t x) (j x) :=
  (hr.snd.get ht ([], [])).snd.get hj 0

private theorem Readable.allocPair (hi : Readable i) (hp : Readable p) (ht : Readable t)
    (hj : Readable j) : Readable fun x => entry (i x) (p x) (t x) (j x) :=
  ((hi.snd.fst.get hp []).get ht []).get hj (0, 0)

private theorem Test.counts (hd : Readable d) (hi : Readable i) (hr : Readable r) :
    Test fun x => Counts (d x) (i x) (r x) := by
  have u : Readable (fun x : Γ × ℕ => x.2) := Readable.input.snd
  have v : Readable (fun x : (Γ × ℕ) × ℕ => x.2) := Readable.input.snd
  have he := Test.eq (hr.lift.lift.fst.get v 0) u.lift
  have ha := hr.lift.lift.count (v.add (.const 1)) u.lift
  have hb := hr.lift.lift.count v u.lift
  unfold Counts numProcesses procLength
  refine Test.and (Test.all hr.fst (Test.lt u hi.snd.fst.len.lift)) ?_
  refine Test.every hd hi.snd.fst.len ?_
  refine Test.and (Test.eq (hr.lift.count (.const 0) u) (.const 0)) ?_
  refine Test.and (Test.le (hr.lift.count hr.fst.len.lift u) (hi.lift.snd.fst.get u []).len) ?_
  exact Test.every hd.lift hr.lift.fst.len
    ((he.imp (Test.eq ha (hb.add (.const 1)))).and (he.not.imp (Test.eq ha hb)))

private theorem Test.loads (hd : Readable d) (hi : Readable i) (hr : Readable r) :
    Test fun x => Loads (d x) (i x) (r x) := by
  have u : Readable (fun x : Γ × ℕ => x.2) := Readable.input.snd
  have v : Readable (fun x : (Γ × ℕ) × ℕ => x.2) := Readable.input.snd
  have hp := hr.lift.lift.fst.get v 0
  have he := hi.lift.lift.allocPair hp (hr.lift.lift.count v hp) u.lift
  have ha := hr.lift.lift.load (v.add (.const 1)) u.lift
  unfold Loads numResources
  refine Test.every hd hi.fst.len ?_
  refine Test.and (Test.eq (hr.lift.load (.const 0) u) (.const 0)) ?_
  exact Test.every hd.lift hr.lift.fst.len ((Test.le ha (hi.lift.lift.fst.get u.lift 0)).and
    (Test.eq (ha.add he.snd) ((hr.lift.lift.load v u.lift).add he.fst)))

private theorem Test.blocked (hd : Readable d) (hi : Readable i) (hr : Readable r) :
    Test fun x => Blocked (d x) (i x) (r x) := by
  have u : Readable (fun x : Γ × ℕ => x.2) := Readable.input.snd
  have v : Readable (fun x : (Γ × ℕ) × ℕ => x.2) := Readable.input.snd
  have hk := hr.lift.count hr.fst.len.lift u
  have hu := Test.lt hk (hi.lift.snd.fst.get u []).len
  have he := hi.lift.lift.allocPair u.lift hk.lift v
  unfold Blocked numProcesses procLength numResources
  refine Test.and (Test.ex hd ((Test.lt u hi.snd.fst.len.lift).and hu)) ?_
  refine Test.every hd hi.snd.fst.len (hu.imp ?_)
  exact Test.ex hd.lift ((Test.lt v hi.fst.len.lift.lift).and
    (Test.lt ((hi.lift.lift.fst.get v 0).add he.snd)
      ((hr.lift.lift.load hr.fst.len.lift.lift v).add he.fst)))

private theorem test_check {c : Γ → Certificate} (hi : Readable i) (hc : Readable c) :
    Test fun x => Check (i x) (c x) := by
  have u : Readable (fun x : Γ × ℕ => x.2) := Readable.input.snd
  have v : Readable (fun x : (Γ × ℕ) × ℕ => x.2) := Readable.input.snd
  have hs := hc.snd.snd.lift.get u ([], [])
  have hr := hc.snd.fst
  have hd := hc.fst
  unfold Check numResources numProcesses procLength
  refine Test.and (Test.all hi.snd.fst (Test.all Readable.input.snd
    (Test.eq Readable.input.snd.len hi.fst.len.lift.lift))) ?_
  refine Test.and (Test.every hd hi.snd.fst.len (Test.and
    ((Test.eq hs.fst.len (hi.lift.snd.fst.get u []).len).and
      (Test.all hs.fst (Test.eq v u.lift)))
    ((Test.counts hd.lift hi.lift hs).and (Test.loads hd.lift hi.lift hs)))) ?_
  refine Test.and (Test.le hi.snd.snd.len hr.fst.len) ?_
  refine Test.and (Test.every hd hi.snd.snd.len
    (Test.eq (hi.snd.snd.lift.get u 0) (hr.fst.lift.get u 0))) ?_
  exact (Test.counts hd hi hr).and ((Test.loads hd hi hr).and (Test.blocked hd hi hr))

end

/-! ### The local checks force the actual counts and usages -/

section

variable {D σ : List ℕ} {i : Instance} {r : Run} {t p j : ℕ}

private theorem next_count (ht : t < σ.length) (p : ℕ) :
    (σ.take (t + 1)).count p = (σ.take t).count p + if σ.getD t 0 = p then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem ht, List.getD_eq_getElem _ _ ht, List.count_append,
    List.count_singleton]
  simp only [beq_iff_eq]

private theorem next_usage (i : Instance) (σ : List ℕ) (t j : ℕ) :
    usage i σ (t + 1) j = usage i σ t j +
      alloc i (σ.getD t 0) ((σ.take t).count (σ.getD t 0)) j :=
  Finset.sum_range_succ _ _

private theorem Counts.correct (hc : Counts D i r) (hp : p < numProcesses i)
    (ht : t ≤ r.1.length) : countAt r t p = (r.1.take t).count p := by
  obtain ⟨hz, -, hs⟩ := hc.2.2 p hp
  induction t with
  | zero => simpa using hz
  | succ t ih =>
    rw [next_count ht, ← ih (by omega)]
    by_cases h : r.1.getD t 0 = p
    · rw [ite_eq_left h]; exact (hs.2 t ht).1 h
    · rw [ite_eq_right h, Nat.add_zero]; exact (hs.2 t ht).2 h

private theorem Counts.final (hc : Counts D i r) (hp : p < numProcesses i) :
    countAt r r.1.length p = r.1.count p := by
  simpa using hc.correct hp (le_refl r.1.length)

private theorem Loads.correct (hl : Loads D i r) (hc : Counts D i r) (hj : j < numResources i)
    (ht : t ≤ r.1.length) : (loadAt r t j : ℤ) = usage i r.1 t j := by
  obtain ⟨hz, hs⟩ := hl.2 j hj
  induction t with
  | zero => simp [hz, usage]
  | succ t ih =>
    have hp : r.1.getD t 0 < numProcesses i := by
      rw [List.getD_eq_getElem _ _ ht]
      exact hc.1 _ (List.getElem_mem ht)
    have he := (hs.2 t ht).2
    rw [next_usage, ← ih (by omega), ← hc.correct hp (by omega)]
    dsimp only [alloc]
    unfold entry at he
    omega

private theorem legal_of_checks (hc : Counts D i r) (hl : Loads D i r) : IsLegal i r.1 := by
  refine ⟨hc.1, fun p hp => ?_, fun t ht j hj => ?_⟩
  · rw [← hc.final hp]
    exact (hc.2.2 p hp).2.1
  · obtain ⟨ht₁, ht₂⟩ := Finset.mem_Icc.mp ht
    rw [← hl.correct hc hj ht₂]
    cases t with
    | zero => omega
    | succ t =>
      have hb := ((hl.2 j hj).2.2 t ht₂).1
      unfold bound
      omega

private theorem deadlocked_of_checks (hc : Counts D i r) (hl : Loads D i r) (hb : Blocked D i r) :
    IsDeadlocked i r.1 := by
  obtain ⟨⟨p, -, hp, hlt⟩, hall⟩ := hb
  rw [hc.final hp] at hlt
  refine ⟨legal_of_checks hc hl, ⟨p, hp, hlt⟩, fun q hq h => ?_⟩
  rw [← hc.final hq] at h
  obtain ⟨j, -, hj, he⟩ := hall.2 q hq h
  refine ⟨j, hj, ?_⟩
  rw [← hc.final hq, ← hl.correct hc hj le_rfl]
  dsimp only [alloc, bound]
  unfold entry at he
  omega

private theorem legal_prefix {τ : List ℕ} (h : IsLegal i (σ ++ τ)) : IsLegal i σ := by
  refine ⟨fun p hp => h.1 p (List.mem_append_left _ hp), fun p hp => ?_, fun t ht j hj => ?_⟩
  · have hb := h.2.1 p hp
    rw [List.count_append] at hb
    omega
  · obtain ⟨ht₁, ht₂⟩ := Finset.mem_Icc.mp ht
    have he : usage i σ t j = usage i (σ ++ τ) t j := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := (Finset.mem_range.mp hk).trans_le ht₂
      rw [List.take_append_of_le_length hk'.le, List.getD_eq_getElem _ _ hk',
        List.getD_eq_getElem (σ ++ τ) 0 (by simp; omega), List.getElem_append_left hk']
    rw [he]
    exact h.2.2 t (Finset.mem_Icc.mpr ⟨ht₁, by simp; omega⟩) j hj

private theorem check_sound {c : Certificate} (h : Check i c) :
    WellFormed i ∧ DeadlockPotentialFeasible i := by
  obtain ⟨hw, hs, hlen, hp, hc, hl, hb⟩ := h
  have hpre : i.2.2 <+: c.2.1.1 := by
    refine List.prefix_iff_getElem.mpr ⟨hlen, fun t ht => ?_⟩
    have he := hp.2 t ht
    dsimp only at he
    rwa [List.getD_eq_getElem _ _ ht, List.getD_eq_getElem _ _ (ht.trans_le hlen)] at he
  obtain ⟨τ, hτ⟩ := hpre
  have hd := deadlocked_of_checks hc hl hb
  rw [← hτ] at hd
  refine ⟨⟨hw, fun p hproc => ?_, legal_prefix hd.1⟩, τ, hd⟩
  obtain ⟨he, hc', hl'⟩ := hs.2 p hproc
  rw [← List.eq_replicate_iff.mpr he]
  exact legal_of_checks hc' hl'

/-! ### Constructing traces -/

private def tabulate {α : Type} (n : ℕ) (f : ℕ → α) := (List.range n).map f

private theorem tabulate_get {α : Type} {n k : ℕ} (f : ℕ → α) (d : α) (hk : k < n) :
    (tabulate n f).getD k d = f k := by
  rw [List.getD_eq_getElem _ _ (by simpa [tabulate] using hk)]
  simp [tabulate]

private def runOf (i : Instance) (σ : List ℕ) : Run :=
  (σ, tabulate (σ.length + 1) fun t =>
    (tabulate (numProcesses i) fun p => (σ.take t).count p,
     tabulate (numResources i) fun j => (usage i σ t j).toNat))

private theorem count_runOf (hp : p < numProcesses i) (ht : t ≤ σ.length) :
    countAt (runOf i σ) t p = (σ.take t).count p := by
  simp only [countAt, runOf, tabulate_get _ _ (Nat.lt_succ_of_le ht), tabulate_get _ _ hp]

private theorem usage_bounds (h : IsLegal i σ) (hj : j < numResources i) (ht : t ≤ σ.length) :
    0 ≤ usage i σ t j ∧ usage i σ t j ≤ bound i j := by
  cases t with
  | zero => simp [usage, bound]
  | succ t => exact h.2.2 _ (Finset.mem_Icc.mpr ⟨by omega, ht⟩) _ hj

private theorem load_runOf (h : IsLegal i σ) (hj : j < numResources i) (ht : t ≤ σ.length) :
    (loadAt (runOf i σ) t j : ℤ) = usage i σ t j := by
  simp only [loadAt, runOf, tabulate_get _ _ (Nat.lt_succ_of_le ht), tabulate_get _ _ hj,
    Int.toNat_of_nonneg (usage_bounds h hj ht).1]

variable {N : ℕ}

private theorem cover {n : ℕ} (hn : n ≤ N) : ∀ k ≤ n, k ∈ List.range (N + 1) :=
  fun _ hk => List.mem_range.mpr (Nat.lt_succ_of_le (hk.trans hn))

private theorem checks_runOf (h : IsLegal i σ) (hn : σ.length ≤ N) (hp : numProcesses i ≤ N)
    (hj : numResources i ≤ N) :
    Counts (List.range (N + 1)) i (runOf i σ) ∧ Loads (List.range (N + 1)) i (runOf i σ) := by
  refine ⟨⟨h.1, cover hp, fun p hproc => ?_⟩, cover hj, fun j hres => ?_⟩
  · refine ⟨?_, ?_, cover hn, fun t ht => ?_⟩
    · simp [count_runOf hproc (Nat.zero_le σ.length)]
    · change countAt (runOf i σ) σ.length p ≤ _
      simpa [count_runOf hproc (le_refl σ.length)] using h.2.1 p hproc
    · change t < σ.length at ht
      rw [count_runOf hproc ht, count_runOf hproc ht.le, next_count ht]
      change (σ.getD t 0 = p → _) ∧ (σ.getD t 0 ≠ p → _)
      exact ⟨fun he => by rw [ite_eq_left he], fun he => by rw [ite_eq_right he, Nat.add_zero]⟩
  · refine ⟨?_, cover hn, fun t ht => ?_⟩
    · have := load_runOf h hres (Nat.zero_le σ.length)
      simpa [usage] using this
    · change t < σ.length at ht
      have hproc : σ.getD t 0 < numProcesses i := by
        rw [List.getD_eq_getElem _ _ ht]
        exact h.1 _ (List.getElem_mem ht)
      have ha := load_runOf (t := t + 1) h hres ht
      have hb := load_runOf h hres ht.le
      have hu := (usage_bounds (t := t + 1) h hres ht).2
      rw [← ha] at hu
      rw [next_usage] at ha
      dsimp only
      rw [show (runOf i σ).1 = σ from rfl, count_runOf hproc ht.le]
      dsimp only [alloc] at ha
      unfold bound at hu
      unfold entry
      omega

private theorem blocked_runOf (h : IsDeadlocked i σ) (hp : numProcesses i ≤ N)
    (hj : numResources i ≤ N) : Blocked (List.range (N + 1)) i (runOf i σ) := by
  obtain ⟨hl, ⟨p, hproc, hun⟩, hb⟩ := h
  have hc : ∀ q < numProcesses i, countAt (runOf i σ) (runOf i σ).1.length q = σ.count q := by
    intro q hq
    change countAt (runOf i σ) σ.length q = _
    simpa using count_runOf hq (le_refl σ.length)
  refine ⟨⟨p, cover hp _ hproc.le, hproc, by rwa [hc p hproc]⟩, cover hp, fun q hq hu => ?_⟩
  rw [hc q hq] at hu
  obtain ⟨j, hres, he⟩ := hb q hq hu
  refine ⟨j, cover hj _ hres.le, hres, ?_⟩
  rw [hc q hq, show (runOf i σ).1 = σ from rfl]
  have hv := load_runOf hl hres (le_refl σ.length)
  dsimp only [alloc, bound] at he
  dsimp only [entry]
  omega

private def cert (N : ℕ) (i : Instance) (σ : List ℕ) : Certificate :=
  (List.range (N + 1), runOf i σ,
    tabulate (numProcesses i) fun p => runOf i (List.replicate (procLength i p) p))

private theorem check_complete (hw : WellFormed i) (hd : IsDeadlocked i σ) (hpre : i.2.2 <+: σ)
    (hn : σ.length ≤ N) (hp : numProcesses i ≤ N) (hj : numResources i ≤ N)
    (hproc : ∀ p < numProcesses i, procLength i p ≤ N) : Check i (cert N i σ) := by
  obtain ⟨hc, hl⟩ := checks_runOf hd.1 hn hp hj
  refine ⟨hw.1, ⟨cover hp, fun p h => ?_⟩, hpre.length_le,
    ⟨cover (hpre.length_le.trans hn), fun t ht => ?_⟩, hc, hl, blocked_runOf hd hp hj⟩
  · dsimp only [cert]
    rw [tabulate_get _ _ h]
    exact ⟨List.eq_replicate_iff.mp rfl, checks_runOf (hw.2.1 p h)
      (by simpa using hproc p h) hp hj⟩
  · change i.2.2.getD t 0 = σ.getD t 0
    rw [List.getD_eq_getElem _ _ ht, List.getD_eq_getElem _ _ (ht.trans_le hpre.length_le)]
    exact hpre.getElem ht

end

/-! ### Polynomial certificate bound -/

-- Count steps, not the numeric values of the allocations. Every scheduled step consumes a
-- distinct position of a decoded process; resource loads need only as many bits as the bounds.
private theorem total_steps {x : Bits} {i : Instance} (hx : bitDecode x = some i) :
    ∑ p ∈ Finset.range (numProcesses i), procLength i p ≤ x.length := by
  obtain ⟨_, r, rfl, _, hr⟩ := decoded_pair_parts hx
  obtain ⟨s, _, rfl, hs, _⟩ := decoded_pair_parts hr
  have hm := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hs
  refine le_trans ?_ (hm.trans (by
    simp only [List.length_append, length_delimit]
    omega))
  rw [Finset.sum_range, ← Fin.sum_univ_fun_getElem]
  apply le_of_eq
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [procLength, List.getD_eq_getElem _ _ p.isLt]
  rfl

private theorem schedule_length {x : Bits} {i : Instance} {σ : List ℕ}
    (hx : bitDecode x = some i) (h : IsLegal i σ) : σ.length ≤ x.length := by
  rw [← List.sum_toFinset_count_eq_length σ]
  have hs : σ.toFinset ⊆ Finset.range (numProcesses i) := fun p hp =>
    Finset.mem_range.mpr (h.1 p (List.mem_toFinset.mp hp))
  exact (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)).trans
    ((Finset.sum_le_sum fun p hp => h.2.1 p (Finset.mem_range.mp hp)).trans (total_steps hx))

private theorem bound_size {x : Bits} {i : Instance} (hx : bitDecode x = some i)
    {j : ℕ} (hj : j < numResources i) : (i.1.getD j 0).size ≤ 3 * x.length := by
  have aux : ∀ l : List ℕ, ∀ n ∈ l, n.size ≤ (bitEncode l).length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro n hn
      change _ ≤ (delimit (bitEncode a) ++ bitEncode l).length
      rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
      rcases List.mem_cons.mp hn with rfl | h
      · omega
      · exact (ih n h).trans (Nat.le_add_left _ _)
  obtain ⟨s, r, rfl, hs, _⟩ := decoded_pair_parts hx
  rw [List.getD_eq_getElem _ _ hj]
  refine (aux _ _ (List.getElem_mem hj)).trans ((decoded_list_nat_encode_length_le hs).trans ?_)
  simp only [List.length_append, length_delimit]
  omega

private def listSize {R : Type} [Semiring R] (n a : R) := n * (2 * a + 1)
private def pairSize {R : Type} [Semiring R] (a b : R) := 2 * a + 1 + b
private def vectorSize {R : Type} [Semiring R] (n : R) := listSize (n + 1) (3 * n)
private def runSize {R : Type} [Semiring R] (n : R) :=
  pairSize (vectorSize n) (listSize (n + 1) (pairSize (vectorSize n) (vectorSize n)))
private def certSize {R : Type} [Semiring R] (n : R) :=
  pairSize (vectorSize n) (pairSize (runSize n) (listSize n (runSize n)))

private theorem pair_bound {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {a : α} {b : β} {m n : ℕ} (ha : (bitEncode a).length ≤ m) (hb : (bitEncode b).length ≤ n) :
    (bitEncode (a, b)).length ≤ pairSize m n := by
  change (delimit (bitEncode a) ++ bitEncode b).length ≤ _
  rw [List.length_append, length_delimit, pairSize]
  omega

private theorem table_bound {α : Type} [BitstringEncoding α] {m n a : ℕ} {f : ℕ → α}
    (hn : n ≤ m) (hf : ∀ k < n, (bitEncode (f k)).length ≤ a) :
    (bitEncode (tabulate n f)).length ≤ listSize m a := by
  have aux : ∀ l : List α, (∀ y ∈ l, (bitEncode y).length ≤ a) →
      (bitEncode l).length ≤ l.length * (2 * a + 1) := by
    intro l hl
    induction l with
    | nil => rw [List.length_nil, Nat.zero_mul]; exact le_refl 0
    | cons y ys ih =>
      have hh := hl y (by simp)
      have ht := ih fun z hz => hl z (by simp [hz])
      change (delimit (bitEncode y) ++ bitEncode ys).length ≤ _
      rw [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
      omega
  refine (aux _ ?_).trans (Nat.mul_le_mul_right _ (by simpa [tabulate] using hn))
  intro y hy
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
  exact hf _ (List.mem_range.mp hk)

private theorem run_bound {x : Bits} {i : Instance} {σ : List ℕ} (hx : bitDecode x = some i)
    (h : IsLegal i σ) : (bitEncode (runOf i σ)).length ≤ runSize x.length := by
  have hn := schedule_length hx h
  have hp : numProcesses i ≤ x.length := decoded_middle_list_length_le hx
  have hj : numResources i ≤ x.length := decoded_fst_list_length_le hx
  refine pair_bound ?_ (table_bound (Nat.succ_le_succ hn) fun t ht => pair_bound ?_ ?_)
  · refine (list_nat_encode_length_le σ (3 * x.length) ?_).trans
      (Nat.mul_le_mul_right _ (by omega))
    intro p hmem
    have := h.1 p hmem
    exact (Nat.size_le.mpr (Nat.lt_two_pow_self (n := p))).trans (by omega)
  · refine table_bound (hp.trans (Nat.le_succ _)) fun p _ => ?_
    rw [BinaryNatEncoding.length_bitEncode]
    have hc : (σ.take t).count p ≤ t := List.count_le_length.trans (List.length_take_le _ _)
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  · refine table_bound (hj.trans (Nat.le_succ _)) fun j hres => ?_
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size (Int.toNat_le.mpr (usage_bounds h hres (Nat.le_of_lt_succ ht)).2)).trans
      (bound_size hx hres)

private theorem cert_bound {x : Bits} {i : Instance} {σ : List ℕ} (hx : bitDecode x = some i)
    (hw : WellFormed i) (h : IsLegal i σ) :
    (bitEncode (cert x.length i σ)).length ≤ certSize x.length := by
  refine pair_bound ?_ (pair_bound (run_bound hx h) (table_bound (decoded_middle_list_length_le hx)
    fun p hp => run_bound hx (hw.2.1 p hp)))
  refine (list_nat_encode_length_le _ (3 * x.length) ?_).trans ?_
  · intro k hk
    have := List.mem_range.mp hk
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  · rw [List.length_range]; exact le_rfl

/-! ### Raw verifier and membership -/

private theorem verifier : ∃ V : Bits × Bits → Bool, IsPolyTime V ∧ ∀ x w,
    V (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Check i c := by
  have hr : Readable (fun z : Instance × Certificate => z) := .input
  obtain ⟨F, hF, h⟩ := test_check hr.fst hr.snd
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hi : PolyDecodable Instance := polyDecodable_prod hl (polyDecodable_prod
    (polyDecodable_list (polyDecodable_list (polyDecodable_list (polyDecodable_prod hn hn)))) hl)
  have hu : PolyDecodable Run :=
    polyDecodable_prod hl (polyDecodable_list (polyDecodable_prod hl hl))
  have hc : PolyDecodable Certificate := polyDecodable_prod hl
    (polyDecodable_prod hu (polyDecodable_list hu))
  have hb : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hb
  have hW := polyAfterFrame.comp hb
  let V : Bits × Bits → Bool := fun q => (bitDecode (α := Instance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && F (delimit q.1 ++ q.2)
  refine ⟨V, ?_, fun x w => ?_⟩
  · refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ hX) (hc _ hW))
      ((polyPack hX hW).comp hF)) ?_
    rintro ⟨x, w⟩
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode, V]
  · cases hx : bitDecode (α := Instance) x with
    | none => simp [V, hx]
    | some i =>
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [V, hx, hw]
      | some c => simp [V, hx, hw, h _ _ (pack_decode hx hw)]

/-- **DEADLOCK POTENTIAL belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem deadlockPotential_mem_NP :
    deadlockPotentialDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨V, hV, hv⟩ := verifier
  refine ⟨certSize Polynomial.X, V, hV, fun x => ?_⟩
  constructor
  · intro hy
    cases hx : bitDecode (α := Instance) x with
    | none => simp [deadlockPotentialDec, hx] at hy
    | some i =>
      simp only [deadlockPotentialDec, hx, decide_eq_true_eq] at hy
      obtain ⟨hw, τ, hd⟩ := hy
      refine ⟨bitEncode (cert x.length i (i.2.2 ++ τ)), ?_, (hv _ _).mpr
        ⟨i, _, hx, bitDecode_bitEncode _, check_complete hw hd (List.prefix_append _ _)
          (schedule_length hx hd.1) (decoded_middle_list_length_le hx)
          (decoded_fst_list_length_le hx) ?_⟩⟩
      · simpa [certSize, runSize, vectorSize, listSize, pairSize] using cert_bound hx hw hd.1
      · intro p hp
        exact (Finset.single_le_sum (f := procLength i) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr hp)).trans (total_steps hx)
  · rintro ⟨w, -, hw⟩
    obtain ⟨i, c, hx, -, hc⟩ := (hv x w).mp hw
    simpa [deadlockPotentialDec, hx] using check_sound hc

end MetaMathlibExt.Complexity.NPComplete.DeadlockPotential
