/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SequencingToMinimizeTardyTasksDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import Mathlib.Data.Fintype.EquivFin

/-!
# SEQUENCING TO MINIMIZE TARDY TASKS belongs to NP

A certificate lists task indices with their start times, finish times and tickets. Late tasks
need distinct tickets below the bound. A final dummy entry lets the verifier check coverage
by looking for zero and then a successor of every in-range index. The verifier need not sort
the entries or rely on their uniqueness. Removing idle time gives short certificates.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeTardyTasks

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw polyDecode polyEncode)
open SequencingToMinimizeWeightedTardiness (IsOneProcessorSchedule)

private abbrev Input := SequencingToMinimizeTardyTasksInstance
private abbrev Row := ℕ × ℕ × ℕ × ℕ
private abbrev Rows := List Row
private abbrev Bits := List Bool

/-! ### Reading fields and testing predicates on possibly noncanonical encodings -/

section
variable {A B D : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding D]

private def Reads (f : A → B) : Prop :=
  ∃ r : Bits → Bits, IsPolyTime r ∧ ∀ s a, bitDecode s = some a → bitDecode (r s) = some (f a)

private def Tests (p : A → Prop) : Prop :=
  ∃ v : Bits → Bool, IsPolyTime v ∧ ∀ s a, bitDecode s = some a → (v s = true ↔ p a)

private theorem root (A : Type) [BitstringEncoding A] : Reads (fun a : A => a) :=
  ⟨_, polyDecode (f := fun s => s) polyEncode, fun _ _ h => h⟩

private theorem Reads.left {f : A → B × D} (hf : Reads f) : Reads (fun a => (f a).1) := by
  obtain ⟨r, hr, h⟩ := hf
  exact ⟨_, hr.comp polyFirstFrame, fun s a hs => (decode_pair_fields (h s a hs)).1⟩

private theorem Reads.right {f : A → B × D} (hf : Reads f) : Reads (fun a => (f a).2) := by
  obtain ⟨r, hr, h⟩ := hf
  exact ⟨_, hr.comp polyAfterFrame, fun s a hs => (decode_pair_fields (h s a hs)).2⟩

private theorem num (n : ℕ) : Reads (fun _ : A => n) :=
  ⟨_, polyConst (bitEncode n), fun _ _ _ => bitDecode_bitEncode n⟩

private theorem value {b : Bits} {n : ℕ} (h : bitDecode b = some n) : decodeNat b = n :=
  Option.some.inj h

variable {f g k : A → ℕ} {p q : A → Prop}

private theorem Reads.lt (hf : Reads f) (hg : Reads g) : Tests (fun a => f a < g a) := by
  obtain ⟨_, hr, h⟩ := hf
  obtain ⟨_, ht, j⟩ := hg
  exact ⟨_, polyNatLt hr ht, fun s a hs => by simp [value (h s a hs), value (j s a hs)]⟩

private theorem Reads.eq (hf : Reads f) (hg : Reads g) : Tests (fun a => f a = g a) := by
  obtain ⟨_, hr, h⟩ := hf
  obtain ⟨_, ht, j⟩ := hg
  exact ⟨_, polyNatEq hr ht, fun s a hs => by simp [value (h s a hs), value (j s a hs)]⟩

open Cslib.Complexity Karp FramedCNF in
-- Select both summands in a two-item SUBSET-SUM check. Normalize all three fields first.
private theorem Reads.sum (hf : Reads f) (hg : Reads g) (hk : Reads k) :
    Tests (fun a => f a + g a = k a) := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨t, ht, j⟩ := hg
  obtain ⟨u, hu, l⟩ := hk
  have hn := NormalizeMachine.isPolyTime_normalizeNat
  have hp := polyPack (hu.comp hn)
    (polyPack (hr.comp hn) ((ht.comp hn).comp StreamScan.polyDelimit))
  refine ⟨_, (StreamScan.polyPair hp (polyConst [true, true])).comp isPolyTime_ssCheck, ?_⟩
  intro s a hs
  have he : delimit (normalizeNat (u s)) ++ (delimit (normalizeNat (r s)) ++
      delimit (normalizeNat (t s))) = encodeSS [f a, g a] (k a) := by
    simp [encodeSS, normalizeNat_eq_encode_decode, value (h s a hs), value (j s a hs),
      value (l s a hs)]
  simp only [Function.comp_apply, he, SSVerify.ssCheck_encode]
  simp [SSVerify.pick]

private theorem Reads.below {xs : A → List B} (hf : Reads f) (hx : Reads xs) :
    Tests (fun a => f a < (xs a).length) := by
  obtain ⟨_, hr, h⟩ := hf
  obtain ⟨_, ht, j⟩ := hx
  exact ⟨_, polyFrameLt hr ht, fun s a hs => by
    simp [frameLt_decode (j s a hs), value (h s a hs)]⟩

private theorem Reads.atIndex {xs : A → List B} (hf : Reads f) (hx : Reads xs) (d : B) :
    Reads (fun a => (xs a).getD (f a) d) := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨t, ht, j⟩ := hx
  refine ⟨_, polyIte (polyFrameLt hr ht) (polyFrameAt hr ht) (polyConst (bitEncode d)), ?_⟩
  intro s a hs
  simp only [frameLt_decode (j s a hs), ← value (h s a hs)]
  by_cases hv : decodeNat (r s) < (xs a).length
  · simpa [hv, List.getD_eq_getElem _ _ hv] using frameAt_decode (j s a hs) hv
  · simp [hv]

private theorem Tests.both (hp : Tests p) (hq : Tests q) : Tests (fun a => p a ∧ q a) := by
  obtain ⟨_, hr, h⟩ := hp
  obtain ⟨_, ht, j⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.and hr ht, fun s a hs => by simp [h s a hs, j s a hs]⟩

private theorem Tests.either (hp : Tests p) (hq : Tests q) : Tests (fun a => p a ∨ q a) := by
  obtain ⟨_, hr, h⟩ := hp
  obtain ⟨_, ht, j⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.or hr ht, fun s a hs => by simp [h s a hs, j s a hs]⟩

private theorem Tests.neg (hp : Tests p) : Tests (fun a => ¬p a) := by
  obtain ⟨_, hr, h⟩ := hp
  exact ⟨_, polyNotB hr, fun s a hs => by simp [← h s a hs]⟩

private theorem Tests.imp (hp : Tests p) (hq : Tests q) : Tests (fun a => p a → q a) := by
  simpa only [imp_iff_not_or] using hp.neg.either hq

private theorem unpack {s b : Bits} {a : A} {y : B} (h : bitDecode s = some a)
    (hb : bitDecode b = some y) : bitDecode (delimit s ++ b) = some (a, y) := by
  change (match undelimit (delimit s ++ b) with
    | none => none
    | some (c, d) => match bitDecode c, bitDecode d with
      | some x, some z => some (x, z)
      | _, _ => none) = some (a, y)
  rw [undelimit_delimit]
  simp [h, hb]

private theorem Reads.every {xs : A → List B} (hx : Reads xs) {P : A → B → Prop}
    (hp : Tests fun z : A × B => P z.1 z.2) : Tests fun a => ∀ y ∈ xs a, P a y := by
  classical
  obtain ⟨_, hr, h⟩ := hx
  obtain ⟨v, hv, j⟩ := hp
  have hid : IsPolyTime (fun s : Bits => s) := polyDecode polyEncode
  refine ⟨_, polyAllF (P := fun s b => v (delimit s ++ b))
    ((polyPack polyFirstFrame polyAfterFrame).comp hv) hid hr, ?_⟩
  intro s a hs
  rw [allF_decode (Q := fun y => decide (P a y)) (h s a hs) (fun b y hb => ?_)]
  · simp
  · rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact j _ (a, y) (unpack hs hb)

private theorem Reads.someRow {xs : A → List B} (hx : Reads xs) {P : A → B → Prop}
    (hp : Tests fun z : A × B => P z.1 z.2) : Tests fun a => ∃ y ∈ xs a, P a y := by
  simpa using (hx.every (P := fun a y => ¬P a y) hp.neg).neg

private theorem Reads.count {xs : A → List B} (hf : Reads f) (hx : Reads xs) :
    Tests (fun a => (xs a).length = f a) := by
  obtain ⟨_, hr, h⟩ := hf
  obtain ⟨_, ht, j⟩ := hx
  exact ⟨_, polyFrameCountEq hr ht, fun s a hs => by
    simp [frameCountEq_decode (j s a hs), value (h s a hs)]⟩

private theorem Reads.le (hf : Reads f) (hg : Reads g) : Tests (fun a => f a ≤ g a) := by
  simpa using (hg.lt hf).neg

private theorem Reads.edge {xs : A → List (ℕ × ℕ)} (hx : Reads xs) (hf : Reads f)
    (hg : Reads g) : Tests (fun a => (f a, g a) ∈ xs a) := by
  obtain ⟨_, hr, h⟩ := hf
  obtain ⟨_, ht, j⟩ := hg
  have hl : Reads (fun z : A × (ℕ × ℕ) => f z.1) :=
    ⟨_, polyFirstFrame.comp hr, fun s a hs => h _ _ (decode_pair_fields hs).1⟩
  have hk : Reads (fun z : A × (ℕ × ℕ) => g z.1) :=
    ⟨_, polyFirstFrame.comp ht, fun s a hs => j _ _ (decode_pair_fields hs).1⟩
  have e := (root (A × (ℕ × ℕ))).right
  have he := hx.someRow (P := fun a b => b.1 = f a ∧ b.2 = g a)
    ((e.left.eq hl).both (e.right.eq hk))
  simpa only [← Prod.mk.injEq, Prod.mk.eta, exists_eq_right] using he

end

/-! ### The certificate test -/

private def edgesOK (i : Input) : Prop :=
  ∀ e ∈ i.2.1, e.1 < i.1.length ∧ e.2 < i.1.length ∧
    ∀ d ∈ i.2.1, e.2 = d.1 → (e.1, d.2) ∈ i.2.1

private def localOK (i : Input) (r : Row) : Prop :=
  let job := i.1.getD r.1 (0, 0)
  0 < job.1 ∧ 0 < job.2 ∧ r.2.1 + job.1 = r.2.2.1 ∧ (job.2 < r.2.2.1 → r.2.2.2 < i.2.2)

private def pairOK (i : Input) (r t : Row) : Prop :=
  ((r.1, t.1) ∈ i.2.1 → r.2.2.1 ≤ t.2.1) ∧
    (r.1 ≠ t.1 → (r.2.2.1 ≤ t.2.1 ∨ t.2.2.1 ≤ r.2.1) ∧
      (r.2.2.2 < i.2.2 → r.2.2.2 ≠ t.2.2.2))

private def accepts (i : Input) (w : Rows) : Prop :=
  0 < i.2.2 ∧ (i.2.2 < i.1.length ∨ i.1.length = i.2.2) ∧ edgesOK i ∧
    (∃ r ∈ w, r.1 = 0) ∧ ∀ r ∈ w, r.1 < i.1.length →
      (∃ t ∈ w, r.1 + 1 = t.1) ∧ localOK i r ∧ ∀ t ∈ w, t.1 < i.1.length → pairOK i r t

private abbrev Env := Input × Rows
private abbrev Edge := ℕ × ℕ

private theorem testEdges : Tests (fun a : Env => edgesOK a.1) := by
  unfold edgesOK
  apply (root Env).left.right.left.every
  have a := root (Env × Edge)
  refine (a.right.left.below a.left.left.left).both
    ((a.right.right.below a.left.left.left).both ?_)
  apply a.left.left.right.left.every
  have b := root ((Env × Edge) × Edge)
  exact (b.left.right.right.eq b.right.left).imp
    (b.left.left.left.right.left.edge b.left.right.left b.right.right)

private theorem testLocal : Tests (fun a : Env × Row => localOK a.1.1 a.2) := by
  have a := root (Env × Row)
  have r := a.right
  have job := r.left.atIndex a.left.left.left (0, 0)
  exact ((num 0).lt job.left).both (((num 0).lt job.right).both
    ((r.right.left.sum job.left r.right.right.left).both
      ((job.right.lt r.right.right.left).imp (r.right.right.right.lt a.left.left.right.right))))

private theorem testPairs : Tests (fun z : (Env × Row) × Row => pairOK z.1.1.1 z.1.2 z.2) := by
  have a := root ((Env × Row) × Row)
  have r := a.left.right
  have t := a.right
  have i := a.left.left.left
  have h := r.right.right.left.le t.right.left
  exact ((i.right.left.edge r.left t.left).imp h).both
    ((r.left.eq t.left).neg.imp ((h.either (t.right.right.left.le r.right.left)).both
      ((r.right.right.right.lt i.right.right).imp
        (r.right.right.right.eq t.right.right.right).neg)))

private theorem testAccepts : Tests (fun a : Env => accepts a.1 a.2) := by
  have a := root Env
  have k := a.left.right.right
  have b := root (Env × Row)
  have c := root ((Env × Row) × Row)
  unfold accepts
  refine ((num 0).lt k).both (((k.below a.left.left).either (k.count a.left.left)).both
    (testEdges.both ?_))
  refine Tests.both ?_ ?_
  · apply a.right.someRow
    exact b.right.left.eq (num 0)
  · apply a.right.every
    refine (b.right.left.below b.left.left.left).imp (Tests.both ?_ (testLocal.both ?_))
    · apply b.left.right.someRow
      exact c.left.right.left.sum (num 1) c.right.left
    · apply b.left.right.every
      exact (c.right.left.below c.left.left.left.left).imp testPairs

private theorem verifier : ∃ v : Bits × Bits → Bool, IsPolyTime v ∧ ∀ x w,
    v (x, w) = true ↔
      ∃ i rows, bitDecode x = some i ∧ bitDecode w = some rows ∧ accepts i rows := by
  obtain ⟨r, hr, h⟩ := testAccepts
  have hp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hl := polyDecodable_list hp
  have hi : PolyDecodable Input := polyDecodable_prod hl (polyDecodable_prod hl polyDecodable_nat)
  have hw : PolyDecodable Rows := polyDecodable_list (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat hp))
  let v := fun z : Bits × Bits => (bitDecode (α := Input) z.1).isSome &&
    (bitDecode (α := Rows) z.2).isSome && r (delimit z.1 ++ z.2)
  refine ⟨v, ?_, ?_⟩
  · have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
    have hx := polyFirstFrame.comp hu
    have hy := polyAfterFrame.comp hu
    refine polyFromRaw (IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and
      (hi _ hx) (hw _ hy)) ((polyPack hx hy).comp hr)) ?_
    rintro ⟨x, y⟩
    have he : bitEncode (x, y) = delimit (bitEncode x) ++ bitEncode y := rfl
    simp [he, StreamScan.unframeBits_encode, v]
  · intro x w
    cases hx : bitDecode (α := Input) x with
    | none => simp [v, hx]
    | some i =>
      cases hw' : bitDecode (α := Rows) w with
      | none => simp [v, hw']
      | some rows => simp [v, hx, hw', h _ (i, rows) (unpack hx hw')]

/-! ### Soundness -/

private theorem sound {i : Input} {w : Rows} (h : accepts i w) :
    WellFormed i ∧ SequencingToMinimizeTardyTasksFeasible i := by
  rcases h with ⟨hk, hn, he, hz, hr⟩
  have cover : ∀ j : ℕ, j ≤ i.1.length → ∃ r ∈ w, r.1 = j := by
    intro j hj
    induction j with
    | zero => exact hz
    | succ j ih =>
      obtain ⟨r, hw, hidx⟩ := ih (by omega)
      obtain ⟨t, ht, hs⟩ := (hr r hw (by omega)).1
      exact ⟨t, ht, by omega⟩
  have rows : ∀ t : Task i, ∃ s f k : ℕ, (t.val, s, f, k) ∈ w := by
    intro t
    obtain ⟨⟨j, s, f, k⟩, hw, hj⟩ := cover t t.isLt.le
    change j = t.val at hj
    subst j
    exact ⟨s, f, k, hw⟩
  choose σ finish ticket hrow using rows
  have hl (t : Task i) : 0 < length i t ∧ 0 < deadline i t ∧ σ t + length i t = finish t ∧
      (deadline i t < finish t → ticket t < i.2.2) := by
    simpa only [localOK, List.getD_eq_getElem _ _ t.isLt, length, deadline, List.get_eq_getElem]
      using (hr _ (hrow t) t.isLt).2.1
  have hf (t : Task i) : σ t < finish t := by
    rw [← (hl t).2.2.1]
    exact Nat.lt_add_of_pos_right (hl t).1
  have hp (t u : Task i) : Prec i t u → finish t ≤ σ u :=
    ((hr _ (hrow t) t.isLt).2.2 _ (hrow u) u.isLt).1
  have hd (t u : Task i) (hne : t ≠ u) : (finish t ≤ σ u ∨ finish u ≤ σ t) ∧
      (ticket t < i.2.2 → ticket t ≠ ticket u) :=
    ((hr _ (hrow t) t.isLt).2.2 _ (hrow u) u.isLt).2 (fun e => hne (Fin.ext e))
  refine ⟨⟨?_, hk, by omega, fun e h' => ⟨(he e h').1, (he e h').2.1⟩, ?_⟩,
    σ, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨t, rfl⟩ := List.mem_iff_get.mp hx
    exact ⟨(hl t).1, (hl t).2.1⟩
  · exact @IsStrictOrder.mk _ _ ⟨fun t h' => (hf t).not_ge (hp t t h')⟩
      ⟨fun t u v h₁ h₂ => (he (t.val, u.val) h₁).2.2 (u.val, v.val) h₂ rfl⟩
  · intro t u e
    by_contra hne
    have := (hd t u hne).1
    have := hf t
    have := hf u
    omega
  · intro t u hlt
    rw [(hl u).2.2.1]
    exact (hd u t (fun e => hlt.ne (congrArg σ e))).1.resolve_right
      (not_le.mpr (hlt.trans (hf t)))
  · intro t u htu
    rw [(hl t).2.2.1]
    exact hp t u htu
  · let late := Finset.univ.filter fun t => deadline i t < σ t + length i t
    have ht : ∀ t ∈ late, ticket t < i.2.2 := by
      intro t hlate
      apply (hl t).2.2.2
      rw [← (hl t).2.2.1]
      exact (Finset.mem_filter.mp hlate).2
    have hc : late.card ≤ (Finset.range i.2.2).card :=
      Finset.card_le_card_of_injOn ticket (fun t h' => Finset.mem_range.mpr (ht t h'))
        (fun t ht' u _ e => by_contra fun hne => (hd t u hne).2 (ht t ht') e)
    simpa using hc

/-! ### Removing idle time -/

private def before (i : Input) (σ : Task i → ℕ) (t : Task i) :=
  Finset.univ.filter fun u => σ u < σ t

private def packed (i : Input) (σ : Task i → ℕ) (t : Task i) : ℕ :=
  ∑ u ∈ before i σ t, length i u

private theorem packed_sep {i : Input} {σ : Task i → ℕ} {t u : Task i} (h : σ t < σ u) :
    packed i σ t + length i t ≤ packed i σ u := by
  have hmem : t ∈ before i σ u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  unfold packed
  rw [← Finset.sum_erase_add _ _ hmem]
  apply Nat.add_le_add_right
  apply Finset.sum_le_sum_of_subset
  intro v hv
  have hv' := (Finset.mem_filter.mp hv).2
  exact Finset.mem_erase.mpr ⟨fun e => hv'.ne (congrArg σ e),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'.trans h⟩⟩

private theorem packed_le {i : Input} {σ : Task i → ℕ} (hs : IsOneProcessorSchedule (length i) σ)
    (t : Task i) : packed i σ t ≤ σ t := by
  suffices ∀ (s : Finset (Task i)) (u : Task i), s ⊆ before i σ u →
      ∑ v ∈ s, length i v ≤ σ u from this _ t (Finset.Subset.refl _)
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro u hu
    rcases s.eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨v, hv, hm⟩ := s.exists_max_image σ h
    rw [← Finset.sum_erase_add _ _ hv]
    refine (Nat.add_le_add_right (ih _ (Finset.erase_ssubset hv) v ?_) _).trans
      (hs.2 u v (Finset.mem_filter.mp (hu hv)).2)
    intro a ha
    obtain ⟨hne, ha'⟩ := Finset.mem_erase.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (hm a ha')
      (fun e => hne (hs.1 e))⟩

/-! ### Constructing a certificate -/

private def entry (i : Input) (σ ticket : Task i → ℕ) (t : Task i) : Row :=
  (t.val, packed i σ t, packed i σ t + length i t, ticket t)

private def certificate (i : Input) (σ ticket : Task i → ℕ) : Rows :=
  (i.1.length, 0, 0, 0) :: List.ofFn (entry i σ ticket)

private theorem complete {i : Input} (hw : WellFormed i)
    (hf : SequencingToMinimizeTardyTasksFeasible i) :
    ∃ σ ticket : Task i → ℕ, (∀ t, ticket t ≤ i.2.2) ∧ accepts i (certificate i σ ticket) := by
  obtain ⟨σ, hs, hp, hc⟩ := hf
  let late := Finset.univ.filter fun t => deadline i t < σ t + length i t
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ↥late) (β := Fin i.2.2)
    (by rw [Fintype.card_coe, Fintype.card_fin]; exact hc)
  let ticket := fun t : Task i => if h : t ∈ late then (e ⟨t, h⟩).val else i.2.2
  have ht (t : Task i) : ticket t ≤ i.2.2 := by
    unfold ticket
    split
    · exact (Fin.isLt _).le
    · exact le_rfl
  have existsRow (j : ℕ) (hj : j ≤ i.1.length) : ∃ r ∈ certificate i σ ticket, r.1 = j := by
    rcases hj.eq_or_lt with h | h
    · exact ⟨_, List.mem_cons_self, h.symm⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨⟨j, h⟩, rfl⟩), rfl⟩
  have actual (r : Row) (hr : r ∈ certificate i σ ticket) (h : r.1 < i.1.length) :
      ∃ t, entry i σ ticket t = r := by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact False.elim (lt_irrefl _ h)
    · exact List.mem_ofFn.mp hr
  obtain ⟨hj, hk, hn, hb, ho⟩ := hw
  refine ⟨σ, ticket, ht, hk, hn.lt_or_eq.imp_right Eq.symm, ?_, existsRow 0 (Nat.zero_le _), ?_⟩
  · intro a ha
    refine ⟨(hb a ha).1, (hb a ha).2, ?_⟩
    intro b h' he
    have ha' : Prec i ⟨a.1, (hb a ha).1⟩ ⟨a.2, (hb a ha).2⟩ := ha
    have h'' : Prec i ⟨a.2, (hb a ha).2⟩ ⟨b.2, (hb b h').2⟩ := by
      change (a.2, b.2) ∈ i.2.1
      rw [he]
      exact h'
    exact ho.toIsTrans.trans _ _ _ ha' h''
  · intro r hr h
    obtain ⟨t, rfl⟩ := actual r hr h
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨u, hu, hidx⟩ := existsRow (t.val + 1) t.isLt
      exact ⟨u, hu, hidx.symm⟩
    · have hjob := hj _ (i.1.get_mem t)
      simp only [localOK, entry, List.getD_eq_getElem _ _ t.isLt]
      refine ⟨hjob.1, hjob.2, rfl, fun hlate => ?_⟩
      have hmem : t ∈ late := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_lt_of_le hlate (Nat.add_le_add_right (packed_le hs t) _)⟩
      rw [show ticket t = (e ⟨t, hmem⟩).val by simp [ticket, hmem]]
      exact Fin.isLt _
    · intro s hs' h'
      obtain ⟨u, rfl⟩ := actual s hs' h'
      simp only [pairOK, entry]
      refine ⟨fun htu => packed_sep (lt_of_lt_of_le (Nat.lt_add_of_pos_right
        (show 0 < length i t from (hj _ (i.1.get_mem t)).1)) (hp t u htu)), ?_⟩
      intro hne
      have htu : t ≠ u := fun he => hne (congrArg Fin.val he)
      refine ⟨(lt_or_gt_of_ne (hs.1.ne htu)).imp packed_sep packed_sep, ?_⟩
      intro hlt heq
      have hm (a : Task i) (ha : ticket a < i.2.2) : a ∈ late := by
        by_contra hnot
        simp [ticket, hnot] at ha
      have h₁ := hm t hlt
      have h₂ := hm u (heq ▸ hlt)
      simp only [ticket, dite_eq_left h₁, dite_eq_left h₂] at heq
      exact htu (congrArg Subtype.val (e.injective (Fin.ext heq)))

/-! ### Certificate length in terms of the original bit string -/

private theorem length_bound {x : Bits} {i : Input} (hx : bitDecode x = some i) (t : Task i) :
    length i t ≤ 2 ^ x.length := by
  obtain ⟨p, q, he, hp, _⟩ := decoded_pair_parts hx
  have hsum : (i.1.map fun a => a.1.size).sum ≤ p.length := by
    refine sum_le_of_decode (fun a : ℕ × ℕ => a.1.size) ?_ hp
    intro b a ha
    obtain ⟨u, v, rfl, hu, _⟩ := decoded_pair_parts ha
    have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le u
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, value hu,
      BinaryNatEncoding.length_encodeNat] at h
    rw [List.length_append, length_delimit]
    omega
  have hm : (length i t).size ≤ p.length :=
    (List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : ℕ × ℕ => a.1.size)
      (i.1.get_mem t))).trans hsum
  apply le_of_lt
  apply Nat.size_le.mp
  rw [he, List.length_append, length_delimit]
  omega

private theorem rows_length (w : Rows) (m : ℕ) (hw : ∀ r ∈ w, r.1.size ≤ m ∧
    r.2.1.size ≤ m ∧ r.2.2.1.size ≤ m ∧ r.2.2.2.size ≤ m) :
    (bitEncode w).length ≤ w.length * (14 * m + 7) := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    have h := hw r List.mem_cons_self
    have ht := ih (fun s hs => hw s (List.mem_cons_of_mem _ hs))
    change (delimit (delimit (bitEncode r.1) ++ (delimit (bitEncode r.2.1) ++
      (delimit (bitEncode r.2.2.1) ++ bitEncode r.2.2.2))) ++ bitEncode rs).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      List.length_cons]
    rw [Nat.succ_mul rs.length]
    omega

private theorem short {x : Bits} {i : Input} (hx : bitDecode x = some i) (hw : WellFormed i)
    (σ ticket : Task i → ℕ) (ht : ∀ t, ticket t ≤ i.2.2) :
    (bitEncode (certificate i σ ticket)).length ≤ 28 * (x.length + 1) ^ 2 := by
  have hn := decoded_fst_list_length_le hx
  have small (a : ℕ) (ha : a ≤ i.1.length) : a.size ≤ 2 * x.length + 1 := by
    have : a.size ≤ a := Nat.size_le.mpr Nat.lt_two_pow_self
    omega
  have finish (t : Task i) : (packed i σ t + length i t).size ≤ 2 * x.length + 1 := by
    have h := Finset.sum_le_card_nsmul (before i σ t) (length i) (2 ^ x.length)
      (fun u _ => length_bound hx u)
    rw [smul_eq_mul] at h
    have hc : (before i σ t).card ≤ x.length := by
      apply le_trans _ hn
      simpa [Task] using Finset.card_le_univ (before i σ t)
    apply Nat.size_le.mpr
    calc
      packed i σ t + length i t ≤ x.length * 2 ^ x.length + 2 ^ x.length :=
        Nat.add_le_add (h.trans (Nat.mul_le_mul_right _ hc)) (length_bound hx t)
      _ = (x.length + 1) * 2 ^ x.length := by rw [Nat.succ_mul]
      _ < 2 ^ (x.length + 1) * 2 ^ x.length :=
        Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
      _ = 2 ^ (2 * x.length + 1) := by rw [← pow_add]; congr 1; omega
  refine (rows_length _ (2 * x.length + 1) ?_).trans ?_
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨small _ le_rfl, small 0 (Nat.zero_le _), small 0 (Nat.zero_le _),
        small 0 (Nat.zero_le _)⟩
    · obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hr
      exact ⟨small _ t.isLt.le, (Nat.size_le_size (Nat.le_add_right _ _)).trans (finish t),
        finish t, small _ ((ht t).trans hw.2.2.1)⟩
  · simp only [certificate, List.length_cons, List.length_ofFn]
    calc
      _ ≤ (x.length + 1) * (14 * (2 * x.length + 1) + 7) :=
        Nat.mul_le_mul_right _ (Nat.succ_le_succ hn)
      _ ≤ 28 * (x.length + 1) ^ 2 := by nlinarith

/-- **SEQUENCING TO MINIMIZE TARDY TASKS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem sequencingToMinimizeTardyTasks_mem_NP :
    sequencingToMinimizeTardyTasksDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨v, hv, h⟩ := verifier
  refine ⟨Polynomial.C 28 * (Polynomial.X + 1) ^ 2, v, hv, fun x => ?_⟩
  constructor
  · intro hyes
    cases hx : bitDecode (α := Input) x with
    | none => simp [sequencingToMinimizeTardyTasksDec, hx] at hyes
    | some i =>
      simp only [sequencingToMinimizeTardyTasksDec, hx, decide_eq_true_eq] at hyes
      obtain ⟨σ, ticket, ht, ha⟩ := complete hyes.1 hyes.2
      refine ⟨bitEncode (certificate i σ ticket), ?_, (h _ _).mpr
        ⟨i, _, hx, bitDecode_bitEncode _, ha⟩⟩
      simpa using short hx hyes.1 σ ticket ht
  · rintro ⟨w, _, hw⟩
    obtain ⟨i, rows, hx, _, ha⟩ := (h x w).mp hw
    simpa only [sequencingToMinimizeTardyTasksDec, hx, decide_eq_true_eq] using sound ha

end MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeTardyTasks
