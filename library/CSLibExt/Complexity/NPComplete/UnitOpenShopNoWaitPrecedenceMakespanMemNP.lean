/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitOpenShopNoWaitPrecedenceMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop

/-!
# No-wait unit open shop with precedence belongs to NP

A certificate gives the job count and a table of operations. Starting at the origin, closure
under the two index increments forces coverage of the whole job-machine rectangle. Each row
gives a job's common window start and the offset of the operation in that window. Pairwise
checks enforce capacity and precedence. Strict increase of time on arcs implies acyclicity.

The verifier uses polynomial-time scans of the actual encoded lists. It never iterates up to
a binary number: in particular, an empty job list needs no entries, however many machines the
instance specifies.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopNoWaitPrecedenceMakespan

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity

private abbrev Instance := UnitFlowShopPrecedenceMakespanInstance

/-- Job, machine, operation start, window start, offset. -/
private abbrev Entry := ℕ × ℕ × ℕ × ℕ × ℕ

private abbrev Certificate := ℕ × List Entry

private def check (i : Instance) (c : Certificate) : Prop :=
  0 < i.1 ∧ UnitJobs i.1 i.2.1 ∧ i.2.1.length = c.1 ∧
  (∀ a ∈ i.2.2.1, a.1 < c.1 ∧ a.2 < c.1) ∧
  (c.1 = 0 ∨ ∃ e ∈ c.2, e.1 = 0 ∧ e.2.1 = 0) ∧
  ∀ e ∈ c.2,
    (e.1 + 1 = c.1 ∨ ∃ f ∈ c.2, e.1 + 1 = f.1 ∧ e.2.1 = f.2.1) ∧
    (e.2.1 + 1 = i.1 ∨ ∃ f ∈ c.2, e.2.1 + 1 = f.2.1 ∧ e.1 = f.1) ∧
    e.1 < c.1 ∧ e.2.1 < i.1 ∧ e.2.2.1 < i.2.2.2 ∧
    e.2.2.2.2 < i.1 ∧ e.2.2.2.1 + e.2.2.2.2 = e.2.2.1 ∧
    ∀ f ∈ c.2,
      (e.1 = f.1 → e.2.2.2.1 = f.2.2.2.1) ∧
      (e.2.2.1 = f.2.2.1 → e.1 = f.1 → e.2.1 = f.2.1) ∧
      (e.2.2.1 = f.2.2.1 → e.2.1 = f.2.1 → e.1 = f.1) ∧
      ∀ a ∈ i.2.2.1, e.1 = a.1 → f.1 = a.2 → e.2.2.1 < f.2.2.1

/-! ### Polynomial-time tests on decoded fields

A field need not have a canonical representation. The raw functions need only preserve
successful decoding; the final verifier separately rejects decoding failures.
-/

section Fields

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def Field (f : α → β) : Prop :=
  ∃ g : List Bool → List Bool, IsPolyTime g ∧
    ∀ x a, bitDecode x = some a → bitDecode (g x) = some (f a)

private def Test (P : α → Prop) : Prop :=
  ∃ g : List Bool → Bool, IsPolyTime g ∧ ∀ x a, bitDecode x = some a → (g x = true ↔ P a)

private theorem Field.self : Field (fun a : α => a) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

private theorem Field.const (n : ℕ) : Field (fun _ : α => n) :=
  ⟨_, polyConst (bitEncode n), fun _ _ _ => bitDecode_bitEncode n⟩

private theorem Field.fst {f : α → β × γ} (h : Field f) : Field (fun a => (f a).1) := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun x a hx => (decode_pair_fields (he x a hx)).1⟩

private theorem Field.snd {f : α → β × γ} (h : Field f) : Field (fun a => (f a).2) := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun x a hx => (decode_pair_fields (he x a hx)).2⟩

private theorem Field.nat {f : α → ℕ} (h : Field f) :
    ∃ g : List Bool → List Bool, IsPolyTime g ∧
      ∀ x a, bitDecode x = some a → decodeNat (g x) = f a := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨g, hg, fun x a hx => Option.some.inj (he x a hx)⟩

variable {P Q : α → Prop} {u v w : α → ℕ}

private theorem Test.and (hp : Test P) (hq : Test Q) : Test (fun a => P a ∧ Q a) := by
  obtain ⟨_, hf, ef⟩ := hp
  obtain ⟨_, hg, eg⟩ := hq
  exact ⟨_, hf.combine Bool.and hg, fun x a h => by simp [ef x a h, eg x a h]⟩

private theorem Test.or (hp : Test P) (hq : Test Q) : Test (fun a => P a ∨ Q a) := by
  obtain ⟨_, hf, ef⟩ := hp
  obtain ⟨_, hg, eg⟩ := hq
  exact ⟨_, hf.combine Bool.or hg, fun x a h => by simp [ef x a h, eg x a h]⟩

private theorem Test.imp (hp : Test P) (hq : Test Q) : Test (fun a => P a → Q a) := by
  obtain ⟨_, hf, ef⟩ := hp
  obtain ⟨_, hg, eg⟩ := hq
  refine ⟨_, hf.combine (fun p q => !p || q) hg, fun x a h => ?_⟩
  dsimp only
  rw [← ef x a h, ← eg x a h]
  simp [imp_iff_not_or]

private theorem Test.eq (hu : Field u) (hv : Field v) : Test (fun a => u a = v a) := by
  obtain ⟨_, hf, ef⟩ := hu.nat
  obtain ⟨_, hg, eg⟩ := hv.nat
  exact ⟨_, polyNatEq hf hg, fun x a h => by simp [ef x a h, eg x a h]⟩

private theorem Test.lt (hu : Field u) (hv : Field v) : Test (fun a => u a < v a) := by
  obtain ⟨_, hf, ef⟩ := hu.nat
  obtain ⟨_, hg, eg⟩ := hv.nat
  exact ⟨_, polyNatLt hf hg, fun x a h => by simp [ef x a h, eg x a h]⟩

private theorem Test.count {l : α → List β} (hl : Field l) (hu : Field u) :
    Test (fun a => (l a).length = u a) := by
  obtain ⟨_, hf, ef⟩ := hl
  obtain ⟨_, hg, eg⟩ := hu.nat
  exact ⟨_, polyFrameCountEq hg hf, fun x a h => by
    rw [frameCountEq_decode (ef x a h), eg x a h, decide_eq_true_iff]⟩

-- Select both numbers in a two-item SUBSET-SUM instance.
private theorem Test.sum (hu : Field u) (hv : Field v) (hw : Field w) :
    Test (fun a => u a + v a = w a) := by
  obtain ⟨f, hf, ef⟩ := hu.nat
  obtain ⟨g, hg, eg⟩ := hv.nat
  obtain ⟨t, ht, et⟩ := hw.nat
  have norm := FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hs := polyPack (ht.comp norm) (polyPack (hf.comp norm)
    ((hg.comp norm).comp StreamScan.polyDelimit))
  refine ⟨_, (StreamScan.polyPair hs (polyConst [true, true])).comp Karp.isPolyTime_ssCheck,
    fun x a h => ?_⟩
  have he := Karp.SSVerify.ssCheck_encode [u a, v a] (w a) [true, true]
  simpa [Function.comp_def, FramedCNF.normalizeNat_eq_encode_decode, ef x a h, eg x a h,
    et x a h, Karp.encodeSS, Karp.SSVerify.pick] using he

private theorem packed {x y : List Bool} {a : α} {b : β} (hx : bitDecode x = some a)
    (hy : bitDecode y = some b) : bitDecode (delimit x ++ y) = some (a, b) := by
  simp [Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit, hx, hy]

private theorem Test.all {l : α → List β} {R : α → β → Prop} (hl : Field l)
    (hr : Test (fun p : α × β => R p.1 p.2)) : Test (fun a => ∀ b ∈ l a, R a b) := by
  classical
  obtain ⟨f, hf, ef⟩ := hl
  obtain ⟨g, hg, eg⟩ := hr
  have hi : IsPolyTime (id : List Bool → List Bool) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAllF (P := fun x y => g (delimit x ++ y))
    ((polyPack polyFirstFrame polyAfterFrame).comp hg) hi hf, fun x a h => ?_⟩
  rw [allF_decode (Q := fun b => decide (R a b)) (ef x a h) (fun y b hy =>
    Bool.eq_iff_iff.mpr ((eg _ (a, b) (packed h hy)).trans decide_eq_true_iff.symm))]
  simp

private theorem Test.any {l : α → List β} {R : α → β → Prop} (hl : Field l)
    (hr : Test (fun p : α × β => R p.1 p.2)) : Test (fun a => ∃ b ∈ l a, R a b) := by
  classical
  obtain ⟨f, hf, ef⟩ := hl
  obtain ⟨g, hg, eg⟩ := hr
  have hi : IsPolyTime (id : List Bool → List Bool) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAnyF (P := fun x y => g (delimit x ++ y))
    ((polyPack polyFirstFrame polyAfterFrame).comp hg) hi hf, fun x a h => ?_⟩
  rw [anyF_decode (Q := fun b => decide (R a b)) (ef x a h) (fun y b hy =>
    Bool.eq_iff_iff.mpr ((eg _ (a, b) (packed h hy)).trans decide_eq_true_iff.symm))]
  simp

end Fields

private theorem check_test : Test (fun p : Instance × Certificate => check p.1 p.2) := by
  unfold check UnitJobs
  repeat' first
    | apply Test.and | apply Test.or | apply Test.all | apply Test.any
    | apply Test.imp | apply Test.sum | apply Test.count | apply Test.eq | apply Test.lt
    | exact Field.self | apply Field.const | apply Field.fst | apply Field.snd

/-! ### Correctness of the table checks -/

private theorem check_sound {i : Instance} {c : Certificate} (h : check i c) :
    WellFormed i ∧ UnitOpenShopNoWaitPrecedenceMakespanFeasible i := by
  obtain ⟨m, jobs, arcs, K⟩ := i
  obtain ⟨n, C⟩ := c
  simp only [check] at h
  obtain ⟨hm, hunit, rfl, harcs, horigin, rows⟩ := h
  -- Walk down the first column and then across each row.
  have first : ∀ j < jobs.length, ∃ e ∈ C, e.1 = j ∧ e.2.1 = 0 := by
    intro j hj
    induction j with
    | zero => exact horigin.resolve_left (by omega)
    | succ j ih =>
      obtain ⟨e, he, hj', hk⟩ := ih (by omega)
      obtain ⟨f, hf, hf₁, hf₂⟩ := (rows e he).1.resolve_left (by omega)
      exact ⟨f, hf, by omega, by omega⟩
  have cover (k : Fin m) (j : Fin jobs.length) : ∃ e ∈ C, e.1 = j.val ∧ e.2.1 = k.val := by
    obtain ⟨k, hk⟩ := k
    dsimp only
    induction k with
    | zero => exact first j j.isLt
    | succ k ih =>
      obtain ⟨e, he, hj, hk'⟩ := ih (by omega)
      obtain ⟨f, hf, hf₁, hf₂⟩ := (rows e he).2.1.resolve_left (by omega)
      exact ⟨f, hf, by omega, by omega⟩
  choose r hr hj hk using cover
  let σ := fun k j => (r k j).2.2.1
  have pair := fun k j l b => (rows _ (hr k j)).2.2.2.2.2.2.2 _ (hr l b)
  have prec (j b : Fin jobs.length) (ha : Prec arcs j b) (k l : Fin m) : σ k j < σ l b :=
    (pair k j l b).2.2.2 _ ha (hj k j) (hj l b)
  let z : Fin m := ⟨0, hm⟩
  have increasing {j b : Fin jobs.length} (p : Relation.TransGen (Prec arcs) j b) :
      σ z j < σ z b := by
    induction p with
    | single ha => exact prec _ _ ha z z
    | tail _ ha ih => exact lt_trans ih (prec _ _ ha z z)
  refine ⟨⟨hm, hunit, harcs, fun j p => lt_irrefl _ (increasing p)⟩,
    σ, ⟨?_, ?_, prec⟩, ?_, ?_⟩
  · intro k j b he
    apply Fin.ext
    exact (hj k j).symm.trans (((pair k j k b).2.2.1 he ((hk k j).trans (hk k b).symm)).trans
      (hj k b))
  · intro j k l he
    apply Fin.ext
    exact (hk k j).symm.trans (((pair k j l j).2.1 he ((hj k j).trans (hj l j).symm)).trans
      (hk l j))
  · intro j
    refine ⟨(r z j).2.2.2.1, fun k => ?_⟩
    have hs := (pair k j z j).1 ((hj k j).trans (hj z j).symm)
    obtain ⟨-, -, -, -, -, hd, ht, -⟩ := rows _ (hr k j)
    unfold σ
    omega
  · exact fun k j => (rows _ (hr k j)).2.2.2.2.1

private theorem check_complete {i : Instance} (hw : WellFormed i)
    (hf : UnitOpenShopNoWaitPrecedenceMakespanFeasible i) :
    ∃ c, check i c ∧ c.2.length = i.2.1.length * i.1 := by
  obtain ⟨m, jobs, arcs, K⟩ := i
  obtain ⟨hm, hunit, harcs, -⟩ := hw
  obtain ⟨σ, ⟨hmach, hjob, hp⟩, hwin, hK⟩ := hf
  choose s hs using hwin
  let row (j : Fin jobs.length) (k : Fin m) : Entry :=
    (j.val, k.val, σ k j, s j, σ k j - s j)
  let C := ((List.finRange jobs.length).product (List.finRange m)).map fun p => row p.1 p.2
  have mem (j k) : row j k ∈ C := List.mem_map.mpr ⟨(j, k),
    List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩, rfl⟩
  refine ⟨(jobs.length, C), ⟨hm, hunit, rfl, harcs, ?_, ?_⟩, ?_⟩
  · by_cases hn : jobs.length = 0
    · exact Or.inl hn
    · exact Or.inr ⟨_, mem ⟨0, Nat.pos_of_ne_zero hn⟩ ⟨0, hm⟩, rfl, rfl⟩
  · intro e he
    obtain ⟨⟨j, k⟩, _, rfl⟩ := List.mem_map.mp he
    have h := hs j k
    dsimp only [row] at *
    refine ⟨?_, ?_, j.isLt, k.isLt, hK k j, by omega, by omega, ?_⟩
    · by_cases h' : j.val + 1 = jobs.length
      · exact Or.inl h'
      · exact Or.inr ⟨_, mem ⟨j.val + 1, by omega⟩ k, rfl, rfl⟩
    · by_cases h' : k.val + 1 = m
      · exact Or.inl h'
      · exact Or.inr ⟨_, mem j ⟨k.val + 1, by omega⟩, rfl, rfl⟩
    · intro f hf
      obtain ⟨⟨b, l⟩, _, rfl⟩ := List.mem_map.mp hf
      dsimp only [row]
      refine ⟨fun hj => congrArg s (Fin.ext hj), ?_, ?_, ?_⟩
      · intro he hj
        obtain rfl := Fin.ext hj
        exact congrArg Fin.val (hjob j he)
      · intro he hk
        obtain rfl := Fin.ext hk
        exact congrArg Fin.val (hmach k he)
      · rintro ⟨_, _⟩ ha rfl rfl
        exact hp j b ha k l
  · simp only [C, List.length_map]
    exact (List.length_product (List.finRange jobs.length) (List.finRange m)).trans (by simp)

/-! ### Size of the certificate constructed above -/

private theorem table_size (C : List Entry) (b : ℕ)
    (h : ∀ e ∈ C, e.1.size ≤ b ∧ e.2.1.size ≤ b ∧ e.2.2.1.size ≤ b ∧
      e.2.2.2.1.size ≤ b ∧ e.2.2.2.2.size ≤ b) :
    (bitEncode C).length ≤ C.length * (18 * b + 9) := by
  induction C with
  | nil => exact Nat.zero_le _
  | cons e C ih =>
    have he := h e (by simp)
    have ht := ih fun f hf => h f (by simp [hf])
    change (delimit (delimit (bitEncode e.1) ++ (delimit (bitEncode e.2.1) ++
      (delimit (bitEncode e.2.2.1) ++ (delimit (bitEncode e.2.2.2.1) ++
        bitEncode e.2.2.2.2)))) ++ bitEncode C).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      List.length_cons, Nat.add_mul]
    omega

private theorem short {x : List Bool} {i : Instance} {c : Certificate}
    (hx : bitDecode x = some i) (hc : check i c) (hlen : c.2.length = i.2.1.length * i.1) :
    (bitEncode c).length ≤ 30 * (x.length + 1) ^ 2 := by
  obtain ⟨m, jobs, arcs, K⟩ := i
  obtain ⟨n, C⟩ := c
  simp only [check] at hc hlen
  obtain ⟨-, hu, rfl, -, -, rows⟩ := hc
  obtain ⟨mw, r, rfl, hm, hr⟩ := decoded_pair_parts hx
  obtain ⟨jw, t, rfl, hj, ht⟩ := decoded_pair_parts hr
  obtain ⟨aw, kw, rfl, -, hK⟩ := decoded_pair_parts ht
  -- Each operation is listed in the input, so even the product of the two dimensions is
  -- bounded by the job payload length. No bound on the machine count alone is needed.
  have hop := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hj
  have counts : jobs.map List.length = jobs.map (fun _ => m) :=
    List.map_congr_left fun job h => (hu job h).1
  rw [counts, List.map_const', List.sum_replicate, smul_eq_mul] at hop
  have hn := decoded_list_length_le hj
  have bound (w : List Bool) (a : ℕ) (ha : bitDecode w = some a) : a.size ≤ w.length + 1 := by
    have h := FramedCNF.length_normalizeNat_le w
    rwa [FramedCNF.normalizeNat_eq_encode_decode, Option.some.inj ha,
      BinaryNatEncoding.length_encodeNat] at h
  have hm' := bound _ _ hm
  have hK' := bound _ _ hK
  have hn' : jobs.length.size ≤ jobs.length := Nat.size_le.2 Nat.lt_two_pow_self
  simp only [List.length_append, length_delimit]
  let b := 2 * mw.length + 1 + (2 * jw.length + 1 + (2 * aw.length + 1 + kw.length)) + 1
  have hC : C.length ≤ b := by unfold b; omega
  have htable := table_size C b fun e he => by
    obtain ⟨-, -, hj', hk, ht', hd, heq, -⟩ := rows e he
    have hs : e.2.2.2.1 ≤ K := by omega
    have := Nat.size_le_size hj'.le
    have := Nat.size_le_size hk.le
    have := Nat.size_le_size ht'.le
    have := Nat.size_le_size hs
    have := Nat.size_le_size hd.le
    unfold b
    omega
  change (delimit (bitEncode jobs.length) ++ bitEncode C).length ≤ 30 * b ^ 2
  rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have hb : 1 ≤ b := by unfold b; omega
  have hnb : jobs.length.size ≤ b := by unfold b; omega
  have hmul := htable.trans (Nat.mul_le_mul_right _ hC)
  nlinarith

/-! ### Verifier on arbitrary bit strings -/

private theorem verifier : ∃ v : List Bool × List Bool → Bool, IsPolyTime v ∧
    ∀ x w, v (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ check i c := by
  obtain ⟨f, hf, he⟩ := check_test
  have hi : PolyDecodable Instance := by
    repeat' first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  have hc : PolyDecodable Certificate := by
    repeat' first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hv := ((hi _ hx).combine Bool.and (hc _ hw)).combine Bool.and ((polyPack hx hw).comp hf)
  refine ⟨fun q => (bitDecode (α := Instance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && f (delimit q.1 ++ q.2),
    polyFromRaw hv ?_, fun x w => ?_⟩
  · rintro ⟨x, w⟩
    have hp : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp [hp, StreamScan.unframeBits_encode]
  · dsimp only
    cases hi' : bitDecode (α := Instance) x with
    | none => simp
    | some i =>
      cases hc' : bitDecode (α := Certificate) w with
      | none => simp
      | some c => simpa using he _ (i, c) (packed hi' hc')

/-- **NO-WAIT OPEN SHOP O|p_ij=1;prec;no-wait|Cmax belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem unitOpenShopNoWaitPrecedenceMakespan_mem_NP :
    unitOpenShopNoWaitPrecedenceMakespanDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨v, hv, he⟩ := verifier
  refine ⟨Polynomial.C 30 * (Polynomial.X + 1) ^ 2, v, hv, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [unitOpenShopNoWaitPrecedenceMakespanDec, hx, he]
  | some i =>
    simp only [unitOpenShopNoWaitPrecedenceMakespanDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hlen⟩ := check_complete hw hf
      exact ⟨bitEncode c, by simpa using short hx hc hlen,
        (he x _).mpr ⟨i, c, hx, bitDecode_bitEncode _, hc⟩⟩
    · rintro ⟨w, -, h⟩
      obtain ⟨j, c, hj, -, hc⟩ := (he x w).mp h
      obtain rfl := Option.some.inj (hx.symm.trans hj)
      exact check_sound hc

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopNoWaitPrecedenceMakespan
