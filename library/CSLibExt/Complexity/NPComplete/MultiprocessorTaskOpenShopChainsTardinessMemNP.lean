/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import Mathlib.Algebra.BigOperators.Fin

/-!
# Membership in NP for the two-machine MPT open shop with chains and total tardiness

A certificate gives start times, an allowance for each job's tardiness, and a list of indices
for the bounded quantifiers. The verifier checks that the list covers every required index.
Precedence at a single stage already rules out cycles. With unit processing times, disjointness
means unequal starts, and a job meets its allowance exactly when every operation starts strictly
before its due date plus the allowance.

The bit-string tests below use the frame operations on the original input. In particular they
work with noncanonical number payloads. The target of the PARTITION reduction computes sums,
both for the individual extended deadlines and for the overall budget.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsTardiness

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MultipurposeFlowShopPrecedenceMakespan (completionTime StagesWellFormed)
open MultiprocessorTaskOpenShopPrecedenceMakespan (IsMPTOpenShopPrecedenceSchedule)
open F3UnitChainsLateJobs (ChainsWellFormed)
open UnitFlowShopPrecedenceMakespan (UnitJobs)

/-! ### Access to decoded fields and tests on them

A context is initially the pair of instance and certificate. An iteration over a list extends
it by one field, the current element. No canonical encoding of the context is required.
-/

section

variable {X A B : Type} [BitstringEncoding X] [BitstringEncoding A] [BitstringEncoding B]

private def Access (f : X → A) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ b x, bitDecode b = some x → bitDecode (g b) = some (f x)

private def Probe (P : X → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ b x, bitDecode b = some x → (g b = true ↔ P x)

private theorem Access.input : Access (fun x : X => x) :=
  ⟨id, isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst, fun _ _ h => h⟩

private theorem Access.const (a : A) : Access (fun _ : X => a) :=
  ⟨_, polyConst (bitEncode a), fun _ _ _ => bitDecode_bitEncode _⟩

private theorem Access.left {f : X → A × B} (h : Access f) : Access (fun x => (f x).1) := by
  obtain ⟨g, hg, H⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun b x hx => (decode_pair_fields (H b x hx)).1⟩

private theorem Access.right {f : X → A × B} (h : Access f) : Access (fun x => (f x).2) := by
  obtain ⟨g, hg, H⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun b x hx => (decode_pair_fields (H b x hx)).2⟩

private theorem Access.lookup {f : X → List A} {i : X → ℕ} (d : A) (h : Access f)
    (hi : Access i) : Access (fun x => (f x).getD (i x) d) := by
  obtain ⟨g, hg, H⟩ := h
  obtain ⟨j, hj, J⟩ := hi
  refine ⟨_, polyIte (polyFrameLt hj hg) (polyFrameAt hj hg) (polyConst (bitEncode d)), ?_⟩
  intro b x hx
  have he : decodeNat (j b) = i x := Option.some.inj (J b x hx)
  dsimp only
  rw [frameLt_decode (H b x hx), ← he]
  by_cases hl : decodeNat (j b) < (f x).length
  · rw [ite_eq_left (decide_eq_true hl), List.getD_eq_getElem _ _ hl]
    exact frameAt_decode (H b x hx) hl
  · simp [hl]

private theorem Access.sum {f : X → List ℕ} (h : Access f) : Access (fun x => (f x).sum) := by
  obtain ⟨g, hg, H⟩ := h
  refine ⟨_, (hg.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp
    polyFirstFrame, ?_⟩
  intro b x hx
  simp only [Function.comp_apply, Partition.reduceToSubsetSum, H b x hx,
    Cslib.Complexity.Karp.encodeSS, firstFrame_delimit]
  exact bitDecode_bitEncode _

private theorem Access.add {f k : X → ℕ} (h : Access f) (hk : Access k) :
    Access (fun x => f x + k x) := by
  obtain ⟨g, hg, H⟩ := h
  obtain ⟨j, hj, J⟩ := hk
  have hs : Access (fun x => [f x, k x]) := by
    refine ⟨_, polyPack hg (polyPack hj (polyConst [])), ?_⟩
    intro b x hx
    rw [decode_list_delimit, decode_list_delimit, H b x hx, J b x hx]
    rfl
  simpa using hs.sum

private theorem Access.length {f : X → List A} (h : Access f) :
    Access (fun x => (f x).length) := by
  obtain ⟨g, hg, H⟩ := h
  have ho : Access (fun x => List.replicate (f x).length 1 : X → List ℕ) := by
    have hm : IsPolyTime (marks (delimit (bitEncode (1 : ℕ)))) := polyBlocks _ _ _
    refine ⟨_, hg.comp hm, ?_⟩
    intro b x hx
    have he := H b x hx
    change (undelimitBlocks (g b)).bind (List.mapM bitDecode) = some (f x) at he
    obtain ⟨ps, hp, hps⟩ := Option.bind_eq_some_iff.mp he
    have hl := length_eq_of_mapM_eq_some _ hps
    rw [Function.comp_apply, blocks_decode_sound hp, marks_frames, ← hl]
    convert bitDecode_bitEncode (List.replicate (f x).length (1 : ℕ)) using 2
    change _ = (((List.replicate _ (1 : ℕ)).map bitEncode).map delimit).flatten
    rw [List.map_replicate, List.map_replicate]
  simpa using ho.sum

variable {P Q : X → Prop}

private theorem Probe.both (hp : Probe P) (hq : Probe Q) : Probe (fun x => P x ∧ Q x) := by
  obtain ⟨g, hg, H⟩ := hp
  obtain ⟨j, hj, J⟩ := hq
  exact ⟨_, combine Bool.and hg hj, fun b x hx => by simp [H b x hx, J b x hx]⟩

private theorem Probe.neg (hp : Probe P) : Probe (fun x => ¬ P x) := by
  obtain ⟨g, hg, H⟩ := hp
  refine ⟨_, polyNotB hg, fun b x hx => ?_⟩
  simp [← H b x hx]

private theorem Probe.imp (hp : Probe P) (hq : Probe Q) : Probe (fun x => P x → Q x) := by
  simpa only [not_and, not_not] using (hp.both hq.neg).neg

private theorem Probe.eq {f k : X → ℕ} (h : Access f) (hk : Access k) :
    Probe (fun x => f x = k x) := by
  obtain ⟨g, hg, H⟩ := h
  obtain ⟨j, hj, J⟩ := hk
  refine ⟨_, polyNatEq hg hj, fun b x hx => ?_⟩
  rw [decide_eq_true_iff, show decodeNat (g b) = f x from Option.some.inj (H b x hx),
    show decodeNat (j b) = k x from Option.some.inj (J b x hx)]

private theorem Probe.lt {f k : X → ℕ} (h : Access f) (hk : Access k) :
    Probe (fun x => f x < k x) := by
  obtain ⟨g, hg, H⟩ := h
  obtain ⟨j, hj, J⟩ := hk
  refine ⟨_, polyNatLt hg hj, fun b x hx => ?_⟩
  rw [decide_eq_true_iff, show decodeNat (g b) = f x from Option.some.inj (H b x hx),
    show decodeNat (j b) = k x from Option.some.inj (J b x hx)]

private theorem Probe.each {f : X → List A} {R : X → A → Prop} (h : Access f)
    (hR : Probe (fun y : X × A => R y.1 y.2)) : Probe (fun x => ∀ a ∈ f x, R x a) := by
  classical
  obtain ⟨g, hg, H⟩ := h
  obtain ⟨j, hj, J⟩ := hR
  let step := fun c a => j (delimit c ++ a)
  have hs : IsPolyTime (fun s => step (firstFrame s) (afterFrame s)) :=
    (polyPack polyFirstFrame polyAfterFrame).comp hj
  refine ⟨_, polyAllF (P := step) hs
    (isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst) hg, ?_⟩
  intro b x hx
  rw [allF_decode (Q := fun a => decide (R x a)) (H b x hx) ?_]
  · simp
  intro p a ha
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  apply J _ (x, a)
  rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
  simp [hx, ha]

private theorem Probe.mem {f : X → List ℕ} {i : X → ℕ} (hi : Access i) (hf : Access f) :
    Probe (fun x => i x ∈ f x) := by
  have he : Probe (fun x => ∀ a ∈ f x, ¬ a = i x) := by
    apply Probe.each hf
    apply Probe.neg
    apply Probe.eq Access.input.right
    obtain ⟨g, hg, H⟩ := hi
    exact ⟨_, polyFirstFrame.comp hg, fun _ _ hx => H _ _ (decode_pair_fields hx).1⟩
  simpa using he.neg

end

/-! ### Certificate conditions -/

private abbrev Input := MultiprocessorTaskOpenShopChainsTardinessInstance

-- Indices, rows of start times, and tardiness allowances.
private abbrev Witness := List ℕ × List (List ℕ) × List ℕ

-- Missing entries denote time zero. This still defines a total schedule; all the feasibility
-- constraints apply also to those entries. The canonical witness fills the entire rectangle.
private def start (w : Witness) (j s : ℕ) : ℕ := (w.2.1.getD j []).getD s 0

private def Covers (l : List ℕ) (n : ℕ) : Prop :=
  0 ∈ l ∧ ∀ a ∈ l, a < n → a + 1 ∈ l

private def Below (l : List ℕ) (n : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ a ∈ l, a < n → P a

private def stages (i : Input) (w : Witness) : Prop :=
  i.1 = 2 ∧ 0 < i.2.1.length ∧ (∀ M ∈ i.2.1, ∀ k ∈ M, k < i.1) ∧
  Below w.1 i.2.1.length fun s => Below w.1 i.2.1.length fun t =>
    (∀ m ∈ i.2.1.getD s [], m ∈ i.2.1.getD t []) →
    (∀ m ∈ i.2.1.getD t [], m ∈ i.2.1.getD s []) → s = t

private def arcs (i : Input) (w : Witness) : Prop :=
  (∀ e ∈ i.2.2.2.1, e.1 < i.2.2.1.length ∧ e.2 < i.2.2.1.length) ∧
  Below w.1 i.2.2.2.1.length fun j => Below w.1 i.2.2.2.1.length fun k =>
    ((i.2.2.2.1.getD j (0, 0)).1 = (i.2.2.2.1.getD k (0, 0)).1 → j = k) ∧
    ((i.2.2.2.1.getD j (0, 0)).2 = (i.2.2.2.1.getD k (0, 0)).2 → j = k)

private def ordered (i : Input) (w : Witness) : Prop :=
  ∀ e ∈ i.2.2.2.1, Below w.1 i.2.1.length fun s => Below w.1 i.2.1.length fun t =>
    start w e.1 s < start w e.2 t

private def separated (i : Input) (w : Witness) : Prop :=
  Below w.1 i.2.2.1.length fun j => Below w.1 i.2.2.1.length fun k =>
  Below w.1 i.2.1.length fun s => Below w.1 i.2.1.length fun t =>
    start w j s = start w k t →
      (j = k → s = t) ∧ (∀ m ∈ i.2.1.getD s [], m ∈ i.2.1.getD t [] → j = k)

private def budget (i : Input) (w : Witness) : Prop :=
  w.2.2.length = i.2.2.1.length ∧ ¬ i.2.2.2.2 < w.2.2.sum ∧
  Below w.1 i.2.2.1.length fun j => Below w.1 i.2.1.length fun s =>
    start w j s < (i.2.2.1.getD j ([], 0)).2 + w.2.2.getD j 0

private def check (i : Input) (w : Witness) : Prop :=
  Covers w.1 i.2.1.length ∧ Covers w.1 i.2.2.1.length ∧ Covers w.1 i.2.2.2.1.length ∧
  stages i w ∧ (∀ j ∈ i.2.2.1, j.1.length = i.2.1.length ∧ ∀ p ∈ j.1, p = 1) ∧
  arcs i w ∧ ordered i w ∧ separated i w ∧ budget i w

-- Apply the closure rules to each field and to the body of every bounded quantifier.
private theorem probeCheck : Probe (fun x : Input × Witness => check x.1 x.2) := by
  unfold check stages arcs ordered separated budget start Covers Below
  apply_rules (maxDepth := 800) [Probe.both, Probe.each, Probe.neg, Probe.imp, Probe.mem,
    Probe.eq, Probe.lt, Access.input, Access.const, Access.lookup, Access.length, Access.sum,
    Access.add, Access.left, Access.right]

/-! ### Correctness of the certificate conditions -/

private theorem Covers.below {l : List ℕ} {n : ℕ} (h : Covers l n) (P : ℕ → Prop) :
    Below l n P ↔ ∀ a : Fin n, P a := by
  have hm (a : ℕ) (ha : a ≤ n) : a ∈ l := by
    induction a with
    | zero => exact h.1
    | succ a ih => exact h.2 _ (ih (by omega)) ha
  exact ⟨fun hb a => hb _ (hm _ a.isLt.le) a.isLt, fun hb a _ ha => hb ⟨a, ha⟩⟩

private theorem stages_iff {i : Input} {w : Witness} (hs : Covers w.1 i.2.1.length) :
    stages i w ↔ i.1 = 2 ∧ StagesWellFormed i.1 i.2.1 := by
  simp only [stages, hs.below, StagesWellFormed, List.length_pos_iff_ne_nil]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro h a b he
    simp only [List.getElem_map] at he
    have ha : a.val < i.2.1.length := by simpa using a.isLt
    have hb : b.val < i.2.1.length := by simpa using b.isLt
    apply Fin.ext
    apply h ⟨_, ha⟩ ⟨_, hb⟩
    all_goals
      simpa only [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb,
        ← List.mem_toFinset, he] using fun m (hm : m ∈ i.2.1[b.val].toFinset) => hm
  · intro h s t hst hts
    rw [List.getD_eq_getElem _ _ s.isLt, List.getD_eq_getElem _ _ t.isLt] at hst hts
    have he := @h ⟨s.val, by simp⟩ ⟨t.val, by simp⟩ (by
      simp only [List.getElem_map]
      exact Finset.ext fun m => by simpa using (show m ∈ i.2.1[s.val] ↔ m ∈ i.2.1[t.val] from
        ⟨hst m, hts m⟩))
    exact Fin.mk.inj he

private theorem arcs_iff {i : Input} {w : Witness} (ha : Covers w.1 i.2.2.2.1.length)
    (hs : Covers w.1 i.2.1.length) (hn : 0 < i.2.1.length) (ho : ordered i w) :
    arcs i w ↔ ChainsWellFormed i.2.2.1.length i.2.2.2.1 := by
  simp only [arcs, ha.below]
  simp only [ordered, hs.below] at ho
  constructor
  · rintro ⟨hb, hu⟩
    have hu' (j k : Fin i.2.2.2.1.length) := hu j k
    simp only [List.getD_eq_getElem _ _ (Fin.isLt _)] at hu'
    refine ⟨List.nodup_iff_injective_get.mpr ?_, hb, ?_, ?_, ?_⟩
    · intro j k he
      exact Fin.ext ((hu' j k).1 (congrArg Prod.fst he))
    · intro a ha' b hb' he
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha'
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hb'
      exact congrArg _ (Fin.ext ((hu' j k).1 he))
    · intro a ha' b hb' he
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha'
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hb'
      exact congrArg _ (Fin.ext ((hu' j k).2 he))
    · have inc {a b : ℕ} (h : Relation.TransGen (fun x y => (x, y) ∈ i.2.2.2.1) a b) :
          start w a 0 < start w b 0 := by
        induction h with
        | single h => exact ho _ h ⟨0, hn⟩ ⟨0, hn⟩
        | tail _ h ih => exact ih.trans (ho _ h ⟨0, hn⟩ ⟨0, hn⟩)
      exact fun _ h => lt_irrefl _ (inc h)
  · rintro ⟨hd, hb, hout, hin, -⟩
    refine ⟨hb, fun j k => ?_⟩
    rw [List.getD_eq_getElem _ _ j.isLt, List.getD_eq_getElem _ _ k.isLt]
    have inj := List.nodup_iff_injective_getElem.mp hd
    exact ⟨fun h => congrArg Fin.val (@inj j k (hout _ (List.getElem_mem j.isLt) _
      (List.getElem_mem k.isLt) h)), fun h => congrArg Fin.val (@inj j k (hin _
        (List.getElem_mem j.isLt) _ (List.getElem_mem k.isLt) h))⟩

private abbrev Times (i : Input) := Fin i.2.2.1.length → Fin i.2.1.length → ℕ

private theorem schedule_iff {i : Input} {w : Witness} (hs : Covers w.1 i.2.1.length)
    (hj : Covers w.1 i.2.2.1.length)
    (hb : ∀ e ∈ i.2.2.2.1, e.1 < i.2.2.1.length ∧ e.2 < i.2.2.1.length)
    (σ : Times i) (he : ∀ j s, start w j.val s.val = σ j s) :
    ordered i w ∧ separated i w ↔ IsMPTOpenShopPrecedenceSchedule i.2.1 i.2.2.2.1 σ := by
  simp only [ordered, separated, hs.below, hj.below, he, List.getD_eq_getElem _ _ (Fin.isLt _),
    Fin.val_inj, IsMPTOpenShopPrecedenceSchedule,
    MultiprocessorTaskOpenShopPrecedenceMakespan.IsMPTOpenShopSchedule,
    Nat.Ico_succ_singleton, Finset.disjoint_singleton, completionTime, Finset.sup_le_iff,
    Finset.mem_univ, forall_true_left, Nat.succ_le_iff]
  constructor
  · rintro ⟨ho, hsep⟩
    refine ⟨⟨fun j s t hst eq => hst ((hsep j j s t eq).1 rfl), ?_⟩, ?_⟩
    · rintro j s k t hne ⟨m, hm, hm'⟩ eq
      have hjk := (hsep j k s t eq).2 m hm hm'
      exact hne (Prod.ext hjk ((hsep j k s t eq).1 hjk))
    · intro j k h t s
      rw [← he, ← he]
      exact ho (j.val, k.val) h s t
  · rintro ⟨⟨hjob, hmach⟩, hprec⟩
    constructor
    · intro e h s t
      let j : Fin i.2.2.1.length := ⟨e.1, (hb e h).1⟩
      let k : Fin i.2.2.1.length := ⟨e.2, (hb e h).2⟩
      exact (he j s).trans_lt ((hprec j k h t s).trans_eq (he k t).symm)
    · intro j k s t eq
      constructor
      · rintro rfl
        exact of_not_not fun h => hjob j s t h eq
      · intro m hm hm'
        by_contra h
        exact hmach j s k t (fun e => h (congrArg Prod.fst e)) ⟨m, hm, hm'⟩ eq

private def late (i : Input) (σ : Times i) (j : Fin i.2.2.1.length) : ℕ :=
  completionTime (fun _ _ => 1) σ j - dueDate i j

private theorem budget_iff {i : Input} {w : Witness} (hs : Covers w.1 i.2.1.length)
    (hj : Covers w.1 i.2.2.1.length) (σ : Times i) (he : ∀ j s, start w j.val s.val = σ j s) :
    budget i w ↔ w.2.2.length = i.2.2.1.length ∧ w.2.2.sum ≤ i.2.2.2.2 ∧
      ∀ j, late i σ j ≤ w.2.2.getD j.val 0 := by
  simp only [budget, hs.below, hj.below, not_lt, late, Nat.sub_le_iff_le_add, dueDate,
    completionTime, Finset.sup_le_iff, Finset.mem_univ, forall_true_left, Nat.succ_le_iff,
    List.getD_eq_getElem _ _ (Fin.isLt _), he, List.get_eq_getElem, add_comm]

private theorem sound {i : Input} {w : Witness} (hc : check i w) :
    WellFormed i ∧ MultiprocessorTaskOpenShopChainsTardinessFeasible i := by
  obtain ⟨hs, hj, ha, hst, hu, har, ho, hsep, hcost⟩ := hc
  have hstage := (stages_iff hs).mp hst
  have hchains := (arcs_iff ha hs hst.2.1 ho).mp har
  let σ : Times i := fun j s => start w j.val s.val
  have hσ := (schedule_iff hs hj har.1 σ (fun _ _ => rfl)).mp ⟨ho, hsep⟩
  obtain ⟨hlen, hsum, hlate⟩ := (budget_iff hs hj σ (fun _ _ => rfl)).mp hcost
  refine ⟨⟨hstage.1, hstage.2, ?_, hchains⟩, σ, hσ, ?_⟩
  · simpa [UnitJobs] using hu
  · have he : List.ofFn (fun j : Fin i.2.2.1.length => w.2.2.getD j.val 0) = w.2.2 := by
      apply List.ext_getElem (by simp [hlen])
      intro j _ h
      rw [List.getElem_ofFn, List.getD_eq_getElem _ _ h]
    apply le_trans (Finset.sum_le_sum (fun j _ => hlate j))
    rwa [← Fin.sum_ofFn, he]

private def indices (i : Input) :=
  List.range (max i.2.1.length (max i.2.2.1.length i.2.2.2.1.length) + 1)

private def witness (i : Input) (σ : Times i) : Witness :=
  (indices i, List.ofFn (fun j => List.ofFn (σ j)), List.ofFn (late i σ))

private theorem complete {i : Input} (hw : WellFormed i) {σ : Times i}
    (hσ : IsMPTOpenShopPrecedenceSchedule i.2.1 i.2.2.2.1 σ)
    (hcost : ∑ j, late i σ j ≤ i.2.2.2.2) : check i (witness i σ) := by
  have cover (n : ℕ) (hn : n ≤ max i.2.1.length (max i.2.2.1.length i.2.2.2.1.length)) :
      Covers (witness i σ).1 n := by
    simp only [Covers, witness, indices, List.mem_range]
    exact ⟨by omega, fun a _ ha => by omega⟩
  have hs := cover i.2.1.length (by omega)
  have hj := cover i.2.2.1.length (by omega)
  have ha := cover i.2.2.2.1.length (by omega)
  have he (j : Fin i.2.2.1.length) (s : Fin i.2.1.length) :
      start (witness i σ) j.val s.val = σ j s := by
    simp [start, witness, List.getD]
  obtain ⟨ho, hsep⟩ := (schedule_iff hs hj hw.2.2.2.2.1 σ he).mpr hσ
  have hst := (stages_iff hs).mpr (show i.1 = 2 ∧ StagesWellFormed i.1 i.2.1 from
    ⟨hw.1, hw.2.1⟩)
  refine ⟨hs, hj, ha, hst, ?_, (arcs_iff ha hs hst.2.1 ho).mpr hw.2.2.2, ho, hsep,
    (budget_iff hs hj σ he).mpr ?_⟩
  · simpa [UnitJobs] using hw.2.2.1
  · simp [witness, Fin.sum_ofFn, hcost, List.getD]

/-! ### Size of a canonical witness

A start is bounded by the job's due date plus the whole budget. The binary size of either
summand is controlled by the length of the original input, not its canonical re-encoding.
-/

private theorem size_data {x : Bits} {i : Input} (hx : bitDecode x = some i) :
    i.2.1.length ≤ x.length ∧ i.2.2.1.length ≤ x.length ∧ i.2.2.2.1.length ≤ x.length ∧
    i.2.2.2.2.size ≤ x.length + 1 ∧ ∀ j, (dueDate i j).size ≤ x.length := by
  obtain ⟨m, r, h₀, -, hr⟩ := decoded_pair_parts hx
  obtain ⟨s, q, h₁, hs, hq⟩ := decoded_pair_parts hr
  obtain ⟨jobs, p, h₂, hj, hp⟩ := decoded_pair_parts hq
  obtain ⟨a, k, h₃, ha, hk⟩ := decoded_pair_parts hp
  have hlen := congrArg List.length h₀
  simp only [h₁, h₂, h₃, List.length_append, length_delimit] at hlen
  have hs' := decoded_list_length_le hs
  have hj' := decoded_list_length_le hj
  have ha' := decoded_list_length_le ha
  have hk' := Cslib.Complexity.FramedCNF.length_normalizeNat_le k
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    BinaryNatEncoding.length_encodeNat, show decodeNat k = i.2.2.2.2 from Option.some.inj hk] at hk'
  refine ⟨hs'.trans (by omega), hj'.trans (by omega), ha'.trans (by omega),
    hk'.trans (by omega), fun j => ?_⟩
  let sizeDue := fun job : List ℕ × ℕ => job.2.size
  have hsum : (i.2.2.1.map sizeDue).sum ≤ jobs.length := by
    refine sum_le_of_decode sizeDue ?_ hj
    rintro b ⟨times, d⟩ hb
    obtain ⟨v, u, rfl, -, hu⟩ := decoded_pair_parts hb
    have hd := Cslib.Complexity.FramedCNF.length_normalizeNat_le u
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, show decodeNat u = d from Option.some.inj hu] at hd
    simp only [sizeDue, List.length_append, length_delimit]
    omega
  exact (List.le_sum_of_mem (List.mem_map_of_mem (f := sizeDue) (i.2.2.1.get_mem j))).trans
    (hsum.trans (by omega))

private theorem witness_length {x : Bits} {i : Input} (hx : bitDecode x = some i) {σ : Times i}
    (hcost : ∑ j, late i σ j ≤ i.2.2.2.2) :
    (bitEncode (witness i σ)).length ≤ 32 * (x.length + 1) ^ 3 := by
  obtain ⟨hs, hj, ha, hk, hd⟩ := size_data hx
  have hl (j) : late i σ j ≤ i.2.2.2.2 :=
    (Finset.single_le_sum (f := late i σ) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)).trans hcost
  have hstart (j s) : (σ j s).size ≤ x.length + 2 := by
    have ht := hl j
    unfold late at ht
    have hu : σ j s + 1 ≤ completionTime (fun _ _ => 1) σ j :=
      Finset.le_sup (f := fun t => σ j t + 1) (Finset.mem_univ s)
    have h₁ := Nat.size_le.mp hk
    have h₂ := Nat.size_le.mp (hd j)
    apply Nat.size_le.mpr
    rw [pow_succ, pow_succ]
    rw [pow_succ] at h₁
    omega
  have hidx := bounded_nat_list_encode_length_le (indices i) (x.length + 1)
    (by simp [indices, hs, hj, ha]) (by simp [indices]; omega)
  have hlate := list_nat_encode_length_le (List.ofFn (late i σ)) (x.length + 1) (by
    intro a h
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
    exact (Nat.size_le_size (hl j)).trans hk)
  rw [List.length_ofFn] at hlate
  have hrows : (bitEncode (List.ofFn (fun j => List.ofFn (σ j)))).length ≤
      i.2.2.1.length * (2 * (i.2.1.length * (2 * (x.length + 2) + 1)) + 1) := by
    change (((List.ofFn (fun j => List.ofFn (σ j))).map bitEncode).map delimit).flatten.length ≤ _
    rw [List.length_flatten, List.map_ofFn, List.map_ofFn, List.map_ofFn, Fin.sum_ofFn]
    refine (Finset.sum_le_card_nsmul _ _ (2 * (i.2.1.length * (2 * (x.length + 2) + 1)) + 1)
      ?_).trans (by simp)
    intro j _
    have hr := list_nat_encode_length_le (List.ofFn (σ j)) (x.length + 2) (by
      intro a h
      obtain ⟨s, rfl⟩ := List.mem_ofFn.mp h
      exact hstart j s)
    rw [List.length_ofFn] at hr
    simp only [Function.comp_apply, length_delimit]
    omega
  change (delimit (bitEncode (indices i)) ++ (delimit (bitEncode (List.ofFn
    (fun j => List.ofFn (σ j)))) ++ bitEncode (List.ofFn (late i σ)))).length ≤ _
  simp only [List.length_append, length_delimit]
  have hr := hrows.trans (Nat.mul_le_mul hj (Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hs)) 1))
  have ht := hlate.trans (Nat.mul_le_mul_right _ hj)
  nlinarith

/-! ### The verifier checks decodability as well as the certificate conditions -/

private theorem verifier_exists : ∃ v : Bits × Bits → Bool, IsPolyTime v ∧
    ∀ x w, v (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ check i c := by
  obtain ⟨g, hg, H⟩ := probeCheck
  have hd : PolyDecodable (Input × Witness) := by
    unfold Input Witness MultiprocessorTaskOpenShopChainsTardinessInstance
    apply_rules [polyDecodable_prod, polyDecodable_list, polyDecodable_nat]
  let raw := fun y => (bitDecode (α := Input × Witness) y).isSome && g y
  have hp : IsPolyTime raw := combine Bool.and
    (hd id (isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst)) hg
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  refine ⟨fun p => raw (delimit p.1 ++ p.2), polyFromRaw ((polyPack (polyFirstFrame.comp hu)
    (polyAfterFrame.comp hu)).comp hp) ?_, ?_⟩
  · rintro ⟨x, w⟩
    change raw (delimit (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w))) ++
      unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w))) = _
    simp [unframeBits_encode]
  · intro x w
    have he : bitDecode (α := Input × Witness) (delimit x ++ w) =
        (bitDecode (α := Input) x).bind fun i => (bitDecode (α := Witness) w).map (i, ·) := by
      rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
      rfl
    cases hx : bitDecode (α := Input) x with
    | none => simp [raw, he, hx]
    | some i =>
      cases hw : bitDecode (α := Witness) w with
      | none => simp [raw, he, hw]
      | some c =>
        have hr := H (delimit x ++ w) (i, c) (by simp [he, hx, hw])
        simp [raw, he, hx, hw, hr]

/-- **`OMPT2|chains; p_ij = 1|∑ T_i` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multiprocessorTaskOpenShopChainsTardiness_mem_NP :
    multiprocessorTaskOpenShopChainsTardinessDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨v, hv, hv'⟩ := verifier_exists
  refine ⟨Polynomial.C 32 * (Polynomial.X + 1) ^ 3, v, hv, fun x => ?_⟩
  simp only [multiprocessorTaskOpenShopChainsTardinessDec, hv']
  cases hx : bitDecode (α := Input) x with
  | none => simp
  | some i =>
    simp only [decide_eq_true_eq, Option.some.injEq]
    constructor
    · rintro ⟨hw, σ, hσ, hcost⟩
      exact ⟨bitEncode (witness i σ), by simpa using witness_length hx (σ := σ) hcost,
        i, witness i σ, rfl, bitDecode_bitEncode _, complete hw hσ hcost⟩
    · rintro ⟨_, -, _, c, rfl, -, hc⟩
      exact sound hc

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsTardiness
