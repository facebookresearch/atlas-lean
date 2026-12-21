/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import Mathlib.Algebra.BigOperators.Fin

/-!
# Membership in NP for two processors, dedicated unit tasks, chains and total completion time

The certificate gives binary completion times in task order and a list of indices. The verifier
checks that this list contains the lengths it needs and is closed under predecessors, so nested
loops over it see every pair of distinct positions, even when two entries coincide. Strictly
increasing completion times certify acyclicity. The target field of the PARTITION reduction
computes both the total completion time and the small sums used to check the index list.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsTotalCompletion

open TwoProcessorUnitDedicatedChainsMakespan (TwoProcessorUnitDedicatedChainsInstance WellFormed
  IsSchedule)
open Computability BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool
-- The auxiliary list comes first, then the completion times. Only the honest certificate
-- needs to be short; soundness permits repetitions or extra indices in the first list.
private abbrev Certificate := List ℕ × List ℕ

/-! ### Loops over decoded data -/

private theorem all_iff {α : Type} [BitstringEncoding α] {x c : Bits} {l : List α}
    {P : Bits → Bits → Bool} (hx : bitDecode x = some l) (Q : α → Prop)
    (h : ∀ p a, bitDecode p = some a → (P c p = true ↔ Q a)) :
    allF P c x = true ↔ ∀ a ∈ l, Q a := by
  classical
  rw [allF_decode (Q := fun a => decide (Q a)) hx (fun p a hp => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, h p a hp])]
  simp [List.all_eq_true]

private theorem any_iff {x c : Bits} {l : List ℕ} {P : Bits → Bits → Bool}
    (hx : bitDecode x = some l) (Q : ℕ → Prop)
    (h : ∀ p, P c p = true ↔ Q (decodeNat p)) :
    anyF P c x = true ↔ ∃ a ∈ l, Q a := by
  classical
  rw [anyF_decode (Q := fun a => decide (Q a)) hx (fun p a hp => by
    have he : decodeNat p = a := Option.some.inj hp
    rw [Bool.eq_iff_iff, decide_eq_true_eq, h, he])]
  simp [List.any_eq_true]

private theorem at_index {α : Type} [BitstringEncoding α] {x : Bits} {l : List α}
    (hx : bitDecode x = some l) {p : Bits} {i : ℕ} (hp : decodeNat p = i) (hi : i < l.length) :
    bitDecode (frameAt p x) = some l[i] := by
  have h := frameAt_decode hx (j := p) (hp.symm ▸ hi)
  simpa only [hp] using h

private def total (x : Bits) := firstFrame (Partition.reduceToSubsetSum x)

private theorem total_eq {x : Bits} {l : List ℕ} (hx : bitDecode x = some l) :
    decodeNat (total x) = l.sum := by
  simp [total, Partition.reduceToSubsetSum, hx, Cslib.Complexity.Karp.encodeSS, decode_encodeNat]

private def closed (u : Bits) : Bool :=
  allF (fun us p => decide (decodeNat p = decodeNat []) ||
    anyF (fun a b => decide (decodeNat (total (delimit b ++ delimit [true])) = decodeNat a))
      p us) u u

private def ClosedUnderPred (l : List ℕ) : Prop := ∀ n, n + 1 ∈ l → n ∈ l

private theorem closed_iff {u : Bits} {l : List ℕ} (hu : bitDecode u = some l) :
    closed u = true ↔ ClosedUnderPred l := by
  unfold closed
  rw [all_iff hu (fun n => n = 0 ∨ ∃ m ∈ l, m + 1 = n) (by
    intro p n hp
    have he : decodeNat p = n := Option.some.inj hp
    rw [Bool.or_eq_true, decide_eq_true_eq, he]
    refine or_congr Iff.rfl (any_iff hu (fun m => m + 1 = n) fun b => ?_)
    have hb : bitDecode (delimit b ++ delimit [true]) = some [decodeNat b, 1] := by
      rw [decode_list_delimit]; rfl
    simp [total_eq hb, he])]
  constructor
  · intro h n hn
    obtain ⟨m, hm, he⟩ := (h _ hn).resolve_left (Nat.succ_ne_zero n)
    exact Nat.succ.inj he ▸ hm
  · rintro h (_ | n) hn
    · exact Or.inl rfl
    · exact Or.inr ⟨n, h n hn, rfl⟩

-- The outer loop receives (indices, list, extra data); the inner loop receives
-- (outer index, list, extra data). Both enumerate the same indices from u.
private def pairs (P : Bits → Bits → Bits → Bits → Bool) (u x z : Bits) : Bool :=
  anyF (fun xs n => frameCountEq n xs) x u &&
    allF (fun c p => allF (fun d q =>
      let xs := firstFrame (afterFrame d)
      let i := firstFrame d
      !(frameLt i xs && frameLt q xs && !decide (decodeNat i = decodeNat q)) ||
        P xs (afterFrame (afterFrame d)) i q)
      (delimit p ++ afterFrame c) (firstFrame c)) (delimit u ++ (delimit x ++ z)) u

private theorem pairs_iff {α : Type} [BitstringEncoding α] {u x z : Bits} {l : List ℕ}
    {xs : List α} {P : Bits → Bits → Bits → Bits → Bool} (hu : bitDecode u = some l)
    (hl : ClosedUnderPred l) (hx : bitDecode x = some xs)
    (Q : Fin xs.length → Fin xs.length → Prop)
    (h : ∀ p q (i j : Fin xs.length), decodeNat p = i.val → decodeNat q = j.val →
      (P x z p q = true ↔ Q i j)) :
    pairs P u x z = true ↔ xs.length ∈ l ∧ ∀ i j, i ≠ j → Q i j := by
  let R := fun i j : ℕ => ∀ (hi : i < xs.length) (hj : j < xs.length),
    i ≠ j → Q ⟨i, hi⟩ ⟨j, hj⟩
  unfold pairs
  rw [Bool.and_eq_true, any_iff hu (fun n => xs.length = n) (fun p => by
    rw [frameCountEq_decode hx, decide_eq_true_eq]),
    all_iff hu (fun i => ∀ j ∈ l, R i j) (by
      intro p i hp
      have he : decodeNat p = i := Option.some.inj hp
      simp only [firstFrame_delimit, afterFrame_delimit]
      refine all_iff hu (R i) fun q j hq => ?_
      have hf : decodeNat q = j := Option.some.inj hq
      simp only [firstFrame_delimit, afterFrame_delimit, frameLt_decode hx, he, hf]
      by_cases hi : i < xs.length
      · by_cases hj : j < xs.length
        · by_cases hij : i = j
          · simp [R, hij]
          · simp [R, hi, hj, hij, h p q ⟨i, hi⟩ ⟨j, hj⟩ he hf]
        · simp [R, hj]
      · simp [R, hi])]
  rw [show (∃ n ∈ l, xs.length = n) ↔ xs.length ∈ l from
    ⟨fun ⟨_, hm, e⟩ => e.symm ▸ hm, fun hn => ⟨_, hn, rfl⟩⟩]
  refine and_congr_right fun hn => ⟨?_, ?_⟩
  · have mem (i : Fin xs.length) : i.val ∈ l :=
      Nat.decreasingInduction (motive := fun k _ => k ∈ l) (fun k _ => hl k) hn i.isLt.le
    exact fun H i j hij => H _ (mem i) _ (mem j) i.isLt j.isLt (fun e => hij (Fin.ext e))
  · exact fun H i _ j _ hi hj hij => H ⟨i, hi⟩ ⟨j, hj⟩ (fun e => hij (congrArg Fin.val e))

/-! ### The scheduling checks -/

private def processorSet (u row : Bits) : Bool :=
  frameLt [] row && allF (fun _ p => decide (decodeNat p < decodeNat (encodeNat 2))) [] row &&
    pairs (fun r _ p q => !decide (decodeNat (frameAt p r) = decodeNat (frameAt q r))) u row []

private def distinctEnds (xs _z p q : Bits) : Bool :=
  let a := frameAt p xs
  let b := frameAt q xs
  !decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) &&
    !decide (decodeNat (afterFrame a) = decodeNat (afterFrame b))

private def precedence (t e : Bits) : Bool :=
  frameLt (firstFrame e) t && frameLt (afterFrame e) t &&
    decide (decodeNat (frameAt (firstFrame e) t) < decodeNat (frameAt (afterFrame e) t))

private def compatible (rows t p q : Bits) : Bool :=
  !decide (decodeNat (frameAt p t) = decodeNat (frameAt q t)) ||
    allF (fun r a => !anyF (fun b k => decide (decodeNat b = decodeNat k)) a r)
      (frameAt q rows) (frameAt p rows)

private def checks (m rows k arcs u t : Bits) : Bool :=
  closed u &&
  anyF (fun c n => frameCountEq n (firstFrame c) && frameCountEq n (afterFrame c))
    (delimit rows ++ t) u &&
  decide (decodeNat m = decodeNat (encodeNat 2)) && decide (decodeNat [] < decodeNat k) &&
  allF processorSet u rows && pairs distinctEnds u arcs [] && allF precedence t arcs &&
  allF (fun _ a => decide (decodeNat [] < decodeNat a)) [] t &&
  pairs compatible u rows t && !decide (decodeNat k < decodeNat (total t))

private def verify (q : Bits × Bits) : Bool :=
  let a := firstFrame q.1
  (bitDecode (α := TwoProcessorUnitDedicatedChainsInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome &&
    checks (firstFrame a) (firstFrame (afterFrame a)) (afterFrame (afterFrame a))
      (afterFrame q.1) (firstFrame q.2) (afterFrame q.2)

private theorem processors_iff {u r : Bits} {l f : List ℕ} (hu : bitDecode u = some l)
    (hl : ClosedUnderPred l) (hr : bitDecode r = some f) :
    processorSet u r = true ↔ f ≠ [] ∧ f.length ∈ l ∧ f.Nodup ∧ ∀ k ∈ f, k < 2 := by
  unfold processorSet
  rw [Bool.and_eq_true, Bool.and_eq_true, frameLt_decode hr, decide_eq_true_eq,
    all_iff hr (· < 2) (fun p n hp => by
      have he : decodeNat p = n := Option.some.inj hp
      simp [he, decode_encodeNat]),
    pairs_iff hu hl hr (fun i j => f.get i ≠ f.get j) (by
      intro p q i j hi hj
      have hp : decodeNat (frameAt p r) = f.get i := Option.some.inj (at_index hr hi i.isLt)
      have hq : decodeNat (frameAt q r) = f.get j := Option.some.inj (at_index hr hj j.isLt)
      simp [hp, hq])]
  change (0 < f.length ∧ _) ∧ _ ↔ _
  rw [List.length_pos_iff, List.nodup_iff_injective_get]
  exact ⟨fun ⟨⟨hne, hb⟩, hn, h⟩ => ⟨hne, hn, fun {i j} e => by_contra fun ne => h i j ne e, hb⟩,
    fun ⟨hne, hn, h, hb⟩ => ⟨⟨hne, hb⟩, hn, fun _ _ ne e => ne (h e)⟩⟩

private def Separated (a : List (ℕ × ℕ)) : Prop :=
  ∀ i j : Fin a.length, i ≠ j → (a.get i).1 ≠ (a.get j).1 ∧ (a.get i).2 ≠ (a.get j).2

private theorem ends_iff {u x : Bits} {l : List ℕ} {a : List (ℕ × ℕ)}
    (hu : bitDecode u = some l) (hl : ClosedUnderPred l) (hx : bitDecode x = some a) :
    pairs distinctEnds u x [] = true ↔ a.length ∈ l ∧ Separated a := by
  apply pairs_iff hu hl hx (fun i j =>
    (a.get i).1 ≠ (a.get j).1 ∧ (a.get i).2 ≠ (a.get j).2)
  intro p q i j hi hj
  obtain ⟨hp, hp'⟩ := decode_pair_fields (at_index hx hi i.isLt)
  obtain ⟨hq, hq'⟩ := decode_pair_fields (at_index hx hj j.isLt)
  change some (decodeNat _) = _ at hp hp' hq hq'
  simp [distinctEnds, Option.some.inj hp, Option.some.inj hp', Option.some.inj hq,
    Option.some.inj hq', List.get_eq_getElem]

private theorem precedence_iff {t e : Bits} {c : List ℕ} {a : ℕ × ℕ}
    (ht : bitDecode t = some c) (he : bitDecode e = some a) :
    precedence t e = true ↔ a.1 < c.length ∧ a.2 < c.length ∧ c.getD a.1 0 < c.getD a.2 0 := by
  obtain ⟨hp, hq⟩ := decode_pair_fields he
  have hi : decodeNat (firstFrame e) = a.1 := Option.some.inj hp
  have hj : decodeNat (afterFrame e) = a.2 := Option.some.inj hq
  simp only [precedence, Bool.and_eq_true, decide_eq_true_eq, frameLt_decode ht, hi, hj, and_assoc]
  refine and_congr_right fun h => and_congr_right fun h' => ?_
  have h₁ : decodeNat (frameAt (firstFrame e) t) = c[a.1] := Option.some.inj (at_index ht hi h)
  have h₂ : decodeNat (frameAt (afterFrame e) t) = c[a.2] := Option.some.inj (at_index ht hj h')
  rw [h₁, h₂, List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h']

private def NoClash (rows : List (List ℕ)) (c : List ℕ) : Prop :=
  ∀ i j : Fin rows.length, i ≠ j → c.getD i.val 0 ≠ c.getD j.val 0 ∨
    ∀ k ∈ rows.get i, k ∉ rows.get j

private theorem compatible_iff {u x t : Bits} {l c : List ℕ} {rows : List (List ℕ)}
    (hu : bitDecode u = some l) (hl : ClosedUnderPred l) (hx : bitDecode x = some rows)
    (ht : bitDecode t = some c) (hlen : rows.length = c.length) :
    pairs compatible u x t = true ↔ rows.length ∈ l ∧ NoClash rows c := by
  apply pairs_iff hu hl hx (fun i j => c.getD i.val 0 ≠ c.getD j.val 0 ∨
    ∀ k ∈ rows.get i, k ∉ rows.get j)
  intro p q i j hi hj
  have h : i.val < c.length := hlen ▸ i.isLt
  have h' : j.val < c.length := hlen ▸ j.isLt
  have h₁ : decodeNat (frameAt p t) = c[i.val] := Option.some.inj (at_index ht hi h)
  have h₂ : decodeNat (frameAt q t) = c[j.val] := Option.some.inj (at_index ht hj h')
  rw [compatible, Bool.or_eq_true, h₁, h₂, List.getD_eq_getElem _ _ h,
    List.getD_eq_getElem _ _ h', Bool.not_eq_true', decide_eq_false_iff_not]
  refine or_congr Iff.rfl (all_iff (at_index hx hi i.isLt) (fun k => k ∉ rows.get j) ?_)
  intro a k ha
  have he : decodeNat a = k := Option.some.inj ha
  rw [Bool.not_eq_true', ← Bool.not_eq_true, any_iff (at_index hx hj j.isLt) (fun n => k = n)
    (fun b => by simp [he])]
  simp [List.get_eq_getElem]

private def Passing (i : TwoProcessorUnitDedicatedChainsInstance) (l c : List ℕ) : Prop :=
  ClosedUnderPred l ∧ (i.1.2.1.length ∈ l ∧ i.1.2.1.length = c.length) ∧
  i.1.1 = 2 ∧ 0 < i.1.2.2 ∧
  (∀ f ∈ i.1.2.1, f ≠ [] ∧ f.length ∈ l ∧ f.Nodup ∧ ∀ k ∈ f, k < 2) ∧
  (i.2.length ∈ l ∧ Separated i.2) ∧
  (∀ a ∈ i.2, a.1 < c.length ∧ a.2 < c.length ∧ c.getD a.1 0 < c.getD a.2 0) ∧
  (∀ n ∈ c, 0 < n) ∧ (i.1.2.1.length ∈ l ∧ NoClash i.1.2.1 c) ∧ c.sum ≤ i.1.2.2

private theorem verify_iff {x w : Bits} {i : TwoProcessorUnitDedicatedChainsInstance}
    {l c : List ℕ} (hx : bitDecode x = some i) (hw : bitDecode w = some (l, c)) :
    verify (x, w) = true ↔ Passing i l c := by
  obtain ⟨⟨m, rows, k⟩, arcs⟩ := i
  obtain ⟨ha, he⟩ := decode_pair_fields hx
  obtain ⟨hm, hb⟩ := decode_pair_fields ha
  obtain ⟨hr, hk⟩ := decode_pair_fields hb
  obtain ⟨hu, ht⟩ := decode_pair_fields hw
  have h₁ : decodeNat (firstFrame (firstFrame x)) = m := Option.some.inj hm
  have h₂ : decodeNat (afterFrame (afterFrame (firstFrame x))) = k := Option.some.inj hk
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checks, Passing, Bool.and_eq_true,
    and_assoc, closed_iff hu]
  refine and_congr_right fun hl => ?_
  rw [any_iff hu (fun n => rows.length = n ∧ c.length = n) (fun p => by
    simp only [firstFrame_delimit, afterFrame_delimit, frameCountEq_decode hr,
      frameCountEq_decode ht, Bool.and_eq_true, decide_eq_true_eq]),
    show (∃ n ∈ l, rows.length = n ∧ c.length = n) ↔ rows.length ∈ l ∧ rows.length = c.length from
      ⟨fun ⟨_, hn, rfl, e⟩ => ⟨hn, e.symm⟩, fun ⟨hn, e⟩ => ⟨_, hn, rfl, e.symm⟩⟩]
  rw [and_assoc]
  refine and_congr_right fun _ => and_congr_right fun hlen => ?_
  rw [all_iff hr _ (fun _ _ h => processors_iff hu hl h), ends_iff hu hl he,
    all_iff he _ (fun _ _ h => precedence_iff ht h),
    all_iff ht (fun n => 0 < n) (fun p n h => by
      have hp : decodeNat p = n := Option.some.inj h
      rw [decide_eq_true_eq, hp]; rfl), compatible_iff hu hl hr ht hlen]
  simp only [decide_eq_true_eq, h₁, h₂, decode_encodeNat, total_eq ht, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, and_assoc]
  rfl

/-! ### Equivalence with the scheduling problem -/

private theorem sound {i : TwoProcessorUnitDedicatedChainsInstance} {l c : List ℕ}
    (h : Passing i l c) :
    WellFormed i ∧ TwoProcessorUnitDedicatedChainsTotalCompletionFeasible i := by
  obtain ⟨⟨m, rows, k⟩, arcs⟩ := i
  obtain ⟨-, ⟨-, hn⟩, rfl, hk, hrow, ⟨-, sep⟩, he, hp, ⟨-, hc⟩, hsum⟩ := h
  let t := fun j : ℕ => c.getD j 0
  have inc {a b : ℕ} (hab : (a, b) ∈ arcs) : t a < t b := (he _ hab).2.2
  have acyclic {a b : ℕ} (hab : Relation.TransGen (fun i j => (i, j) ∈ arcs) a b) : t a < t b := by
    induction hab with
    | single h => exact inc h
    | tail _ h ih => exact lt_trans ih (inc h)
  have pos (j : Fin rows.length) : 0 < t j := by
    have hj : j.val < c.length := hn ▸ j.isLt
    unfold t
    rw [List.getD_eq_getElem _ _ hj]
    exact hp _ (List.getElem_mem hj)
  refine ⟨⟨⟨Nat.succ_pos 1, ?_, hk⟩, rfl, ?_, ?_, ?_, ?_, fun _ e => lt_irrefl _ (acyclic e)⟩,
    fun j => t j - 1, ⟨?_, ?_⟩, ?_⟩
  · exact fun f hf => ⟨(hrow f hf).1, (hrow f hf).2.2⟩
  · refine List.nodup_iff_injective_get.mpr fun {a b} e => ?_
    exact by_contra fun ne => (sep a b ne).1 (congrArg Prod.fst e)
  · intro a ha
    exact ⟨hn.symm ▸ (he a ha).1, hn.symm ▸ (he a ha).2.1⟩
  · intro a ha b hb e
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hb
    exact congrArg arcs.get (by_contra fun h => (sep i j h).1 e)
  · intro a ha b hb e
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hb
    exact congrArg arcs.get (by_contra fun h => (sep i j h).2 e)
  · rintro a b hab ⟨r, hr, hr'⟩
    have hne : t a ≠ t b := (hc a b hab).resolve_right (fun d => d r hr hr')
    have := pos a
    have := pos b
    dsimp only
    omega
  · intro a b hab
    have := inc hab
    have := pos a
    dsimp only
    omega
  · have eq : List.ofFn (fun j : Fin rows.length => t j - 1 + 1) = c := by
      apply List.ext_get (by simpa using hn)
      intro n h₁ h₂
      have h₃ : n < rows.length := by simpa using h₁
      simp only [List.get_eq_getElem, List.getElem_ofFn]
      rw [Nat.sub_add_cancel (pos ⟨n, h₃⟩)]
      exact List.getD_eq_getElem _ _ h₂
    rw [← List.sum_ofFn, eq]
    exact hsum

private theorem complete {i : TwoProcessorUnitDedicatedChainsInstance} {N : ℕ}
    (hr : i.1.2.1.length ≤ N) (ha : i.2.length ≤ N)
    (hf : ∀ f ∈ i.1.2.1, f.length ≤ N) (hw : WellFormed i)
    {s : Fin i.1.2.1.length → ℕ} (hs : IsSchedule i s) (hk : (∑ j, (s j + 1)) ≤ i.1.2.2) :
    Passing i (List.range (N + 1)) (List.ofFn fun j => s j + 1) := by
  obtain ⟨⟨-, hrow, hk'⟩, hm, hnd, hbounds, hsucc, hpred, -⟩ := hw
  let c := List.ofFn fun j => s j + 1
  have get (j : Fin i.1.2.1.length) : c.getD j.val 0 = s j + 1 := by
    rw [List.getD_eq_getElem _ _ (by simp [c])]
    simp [c]
  refine ⟨?_, ⟨List.mem_range.mpr (by omega), List.length_ofFn.symm⟩, hm, hk', ?_,
    ⟨List.mem_range.mpr (by omega), ?_⟩, ?_, ?_, ⟨List.mem_range.mpr (by omega), ?_⟩, ?_⟩
  · intro n hn
    rw [List.mem_range] at hn ⊢
    omega
  · intro f h
    obtain ⟨hne, hnodup, hlt⟩ := hrow f h
    exact ⟨hne, List.mem_range.mpr (Nat.lt_succ_of_le (hf _ h)), hnodup, hm ▸ hlt⟩
  · intro a b h
    have ne := (List.nodup_iff_injective_get.mp hnd).ne h
    exact ⟨fun e => ne (hsucc _ (List.get_mem _ a) _ (List.get_mem _ b) e),
      fun e => ne (hpred _ (List.get_mem _ a) _ (List.get_mem _ b) e)⟩
  · rintro ⟨a, b⟩ h
    obtain ⟨h₁, h₂⟩ := hbounds _ h
    let j : Fin i.1.2.1.length := ⟨a, h₁⟩
    let j' : Fin i.1.2.1.length := ⟨b, h₂⟩
    refine ⟨by simpa using h₁, by simpa using h₂, ?_⟩
    change c.getD j.val 0 < c.getD j'.val 0
    rw [get, get]
    exact Nat.succ_lt_succ (hs.2 j j' h)
  · intro n hn
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hn
    exact Nat.succ_pos _
  · intro a b hab
    change c.getD a.val 0 ≠ c.getD b.val 0 ∨ _
    rw [get, get]
    by_cases h : s a + 1 = s b + 1
    · right
      intro r hr hr'
      have := hs.1 a b hab ⟨r, hr, hr'⟩
      omega
    · exact Or.inl h
  · simpa only [List.sum_ofFn] using hk

/-! ### Polynomial time on raw strings -/

private theorem polyTotal : IsPolyTime total :=
  Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame

private theorem polyClosed {u : Bits → Bits} (hu : IsPolyTime u) :
    IsPolyTime fun s => closed (u s) := by
  unfold closed
  apply polyAllF _ hu hu
  apply combine Bool.or (polyNatEq polyAfterFrame (polyConst []))
  apply polyAnyF _ polyAfterFrame polyFirstFrame
  exact polyNatEq ((polyPack polyAfterFrame (polyConst (delimit [true]))).comp polyTotal)
    polyFirstFrame

private theorem polyPairs {P : Bits → Bits → Bits → Bits → Bool}
    (h : ∀ {x z p q : Bits → Bits}, IsPolyTime x → IsPolyTime z → IsPolyTime p → IsPolyTime q →
      IsPolyTime fun s => P (x s) (z s) (p s) (q s))
    {u x z : Bits → Bits} (hu : IsPolyTime u) (hx : IsPolyTime x) (hz : IsPolyTime z) :
    IsPolyTime fun s => pairs P (u s) (x s) (z s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  unfold pairs
  refine combine Bool.and (polyAnyF (P := fun xs n => frameCountEq n xs)
    (polyFrameCountEq a f) hx hu) ?_
  apply polyAllF _ (polyPack hu (polyPack hx hz)) hu
  apply polyAllF _ (polyPack a (f.comp a)) (f.comp f)
  have xs := (f.comp a).comp f
  have i := f.comp f
  exact combine Bool.or (polyNotB (combine Bool.and (combine Bool.and
    (polyFrameLt i xs) (polyFrameLt a xs)) (polyNotB (polyNatEq i a))))
      (h xs ((f.comp a).comp a) i a)

private theorem polyChecks {m rows k arcs u t : Bits → Bits}
    (hm : IsPolyTime m) (hr : IsPolyTime rows) (hk : IsPolyTime k) (he : IsPolyTime arcs)
    (hu : IsPolyTime u) (ht : IsPolyTime t) :
    IsPolyTime fun s => checks (m s) (rows s) (k s) (arcs s) (u s) (t s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have zero := polyConst []
  have two := polyConst (encodeNat 2)
  have hrow : IsPolyTime fun s => processorSet (firstFrame s) (afterFrame s) := by
    unfold processorSet
    refine combine Bool.and (combine Bool.and (polyFrameLt zero a) ?_) (polyPairs ?_ f a zero)
    · exact polyAllF (P := fun _ p => decide (decodeNat p < decodeNat (encodeNat 2)))
        (polyNatLt a two) zero a
    · intro _ _ _ _ r _ p q
      exact polyNotB (polyNatEq (polyFrameAt p r) (polyFrameAt q r))
  have hend : IsPolyTime fun s => pairs distinctEnds (u s) (arcs s) [] := by
    refine polyPairs ?_ hu he zero
    intro _ _ _ _ xs _ p q
    have i := polyFrameAt p xs
    have j := polyFrameAt q xs
    exact combine Bool.and (polyNotB (polyNatEq (i.comp f) (j.comp f)))
      (polyNotB (polyNatEq (i.comp a) (j.comp a)))
  have hprec : IsPolyTime fun s => precedence (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyFrameLt (a.comp f) f) (polyFrameLt (a.comp a) f))
      (polyNatLt (polyFrameAt (a.comp f) f) (polyFrameAt (a.comp a) f))
  have hcompat : IsPolyTime fun s => pairs compatible (u s) (rows s) (t s) := by
    refine polyPairs ?_ hu hr ht
    intro _ _ _ _ rs ts p q
    unfold compatible
    refine combine Bool.or (polyNotB (polyNatEq (polyFrameAt p ts) (polyFrameAt q ts))) ?_
    apply polyAllF _ (polyFrameAt q rs) (polyFrameAt p rs)
    exact polyNotB (polyAnyF (P := fun b k => decide (decodeNat b = decodeNat k))
      (polyNatEq f a) a f)
  unfold checks
  refine combine Bool.and ?_ (polyNotB (polyNatLt hk (ht.comp polyTotal)))
  refine combine Bool.and ?_ hcompat
  refine combine Bool.and ?_ (polyAllF (P := fun _ n => decide (decodeNat [] < decodeNat n))
    (polyNatLt zero a) zero ht)
  refine combine Bool.and ?_ (polyAllF hprec ht he)
  refine combine Bool.and ?_ hend
  refine combine Bool.and ?_ (polyAllF hrow hu hr)
  refine combine Bool.and ?_ (polyNatLt zero hk)
  refine combine Bool.and (combine Bool.and (polyClosed hu) ?_) (polyNatEq hm two)
  apply polyAnyF _ (polyPack hr ht) hu
  exact combine Bool.and (polyFrameCountEq a (f.comp f)) (polyFrameCountEq a (f.comp a))

private theorem polyVerify : IsPolyTime verify := by
  have hbits : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp hbits
  have w := polyAfterFrame.comp hbits
  have hlist := polyDecodable_list polyDecodable_nat
  have hi : PolyDecodable TwoProcessorUnitDedicatedChainsInstance :=
    polyDecodable_prod (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list hlist) polyDecodable_nat))
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have a := x.comp polyFirstFrame
  have b := a.comp polyAfterFrame
  have hc := polyChecks (a.comp polyFirstFrame) (b.comp polyFirstFrame) (b.comp polyAfterFrame)
    (x.comp polyAfterFrame) (w.comp polyFirstFrame) (w.comp polyAfterFrame)
  refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ x)
    (polyDecodable_prod hlist hlist _ w)) hc) ?_
  rintro ⟨p, q⟩
  have enc : bitEncode (p, q) = delimit (bitEncode p) ++ bitEncode q := rfl
  simp only [enc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### Certificate size and NP membership -/

private theorem input_bounds {x : Bits} {i : TwoProcessorUnitDedicatedChainsInstance}
    (hx : bitDecode x = some i) :
    i.1.2.1.length ≤ x.length ∧ i.2.length ≤ x.length ∧
      (∀ f ∈ i.1.2.1, f.length ≤ x.length) ∧ i.1.2.2.size ≤ x.length + 1 := by
  obtain ⟨⟨m, rows, k⟩, arcs⟩ := i
  obtain ⟨a, e, rfl, ha, he⟩ := decoded_pair_parts hx
  obtain ⟨d, b, rfl, -, hb⟩ := decoded_pair_parts ha
  obtain ⟨r, p, rfl, hr, hp⟩ := decoded_pair_parts hb
  have hrows := decoded_list_length_le hr
  have harcs := decoded_list_length_le he
  have hsum := sum_le_of_decode (fun f : List ℕ => f.length)
    (fun _ _ h => decoded_list_length_le h) hr
  have hk : k.size ≤ p.length + 1 := by
    have h : decodeNat p = k := Option.some.inj hp
    rw [← h, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p
  simp only [List.length_append, length_delimit]
  refine ⟨by omega, by omega, ?_, by omega⟩
  intro f hf
  exact (List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) hf)).trans
    (hsum.trans (by omega))

private theorem short {n : ℕ} {c : List ℕ} (hn : c.length ≤ n) (hs : c.sum.size ≤ n + 1) :
    (bitEncode (List.range (n + 1), c)).length ≤ 10 * (n + 1) ^ 2 := by
  have hi := bounded_nat_list_encode_length_le (List.range (n + 1)) (n + 1)
    (by simp) (fun _ h => List.mem_range.mp h)
  have hc := list_nat_encode_length_le c (n + 1) (fun _ h =>
    (Nat.size_le_size (List.le_sum_of_mem h)).trans hs)
  change (delimit (bitEncode (List.range (n + 1))) ++ bitEncode c).length ≤ _
  rw [List.length_append, length_delimit]
  nlinarith [Nat.mul_le_mul_right (2 * (n + 1) + 1) hn]

/-- **DEDICATED-PROCESSOR SCHEDULING `P2|chains;p_i=1;fix_i|ΣC_i` belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorUnitDedicatedChainsTotalCompletion_mem_NP :
    twoProcessorUnitDedicatedChainsTotalCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 10 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := TwoProcessorUnitDedicatedChainsInstance) x with
  | none => simp [twoProcessorUnitDedicatedChainsTotalCompletionDec, verify, hx]
  | some i =>
    simp only [twoProcessorUnitDedicatedChainsTotalCompletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, s, hs, hk⟩
      obtain ⟨hr, ha, hf, hsize⟩ := input_bounds hx
      let c := List.ofFn fun j => s j + 1
      refine ⟨bitEncode (List.range (x.length + 1), c), ?_,
        (verify_iff hx (bitDecode_bitEncode _)).mpr (complete hr ha hf hw hs hk)⟩
      have hsum : c.sum ≤ i.1.2.2 := by simpa only [c, List.sum_ofFn] using hk
      simpa using short (c := c) (n := x.length) (by simpa [c] using hr)
        ((Nat.size_le_size hsum).trans hsize)
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some cert => exact sound ((verify_iff hx hw).mp hv)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsTotalCompletion
