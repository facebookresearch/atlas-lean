/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopThreeMachinesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.OfFn
import Mathlib.Order.Interval.Set.Disjoint

/-!
# Three-processor multiprocessor-task open shop belongs to NP

The certificate gives a table of start and finish times. To check every task and every pair of
conflicting tasks by scans over frames, it also supplies a list of indices. We check that the list
contains the two dimensions and is closed under taking predecessors of positive numbers. Thus it
cannot skip any row or column. A feasible schedule gives such a certificate of length at most
`26 * (x.length + 1) ^ 3`, since each endpoint is at most the makespan bound. We never count up
to that binary bound.

`Reads` and `Checks` assemble the verifier from polynomial-time operations on raw frames. The
checks work for every payload the decoder accepts, not just canonical encodings.

Source: the use of the SUBSET-SUM machine with both summands selected in `Checks.add` follows
`CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP` (`polyAddEq`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopThreeMachines

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw polyDecode
  polyEncode)
open MultipurposeFlowShopThreeJobs (MultipurposeFlowShopThreeJobsInstance Job Stage processingTime)
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open MultiprocessorTaskOpenShopPrecedenceMakespan (IsMPTOpenShopSchedule)

/-! ### Building checks on decoded data from raw frame operations -/

section

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

-- A reader may return any payload decoding to the right answer.
private def Reads (f : α → β) : Prop :=
  ∃ r : Bits → Bits, IsPolyTime r ∧ ∀ x a, bitDecode x = some a → bitDecode (r x) = some (f a)

-- Decodability itself is checked separately at the outermost level.
private def Checks (P : α → Prop) : Prop :=
  ∃ t : Bits → Bool, IsPolyTime t ∧ ∀ x a, bitDecode x = some a → (t x = true ↔ P a)

private theorem Reads.input : Reads (fun a : α => a) :=
  ⟨id, polyDecode polyEncode, fun _ _ h => h⟩

private theorem Reads.const (b : β) : Reads (fun _ : α => b) :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode b⟩

private theorem Reads.fst {f : α → β × γ} (hf : Reads f) : Reads (fun a => (f a).1) := by
  obtain ⟨r, hr, h⟩ := hf
  exact ⟨_, hr.comp polyFirstFrame, fun x a hx => (decode_pair_fields (h x a hx)).1⟩

private theorem Reads.snd {f : α → β × γ} (hf : Reads f) : Reads (fun a => (f a).2) := by
  obtain ⟨r, hr, h⟩ := hf
  exact ⟨_, hr.comp polyAfterFrame, fun x a hx => (decode_pair_fields (h x a hx)).2⟩

private theorem Reads.lift {f : α → β} (hf : Reads f) : Reads (fun a : α × γ => f a.1) := by
  obtain ⟨r, hr, h⟩ := hf
  exact ⟨_, polyFirstFrame.comp hr, fun x a hx => h _ _ (decode_pair_fields hx).1⟩

private theorem Reads.get {l : α → List β} {j : α → ℕ} (hl : Reads l) (hj : Reads j) (d : β) :
    Reads (fun a => (l a).getD (j a) d) := by
  obtain ⟨r, hr, h⟩ := hl
  obtain ⟨s, hs, k⟩ := hj
  refine ⟨_, polyIte (polyFrameLt hs hr) (polyFrameAt hs hr) (polyConst (bitEncode d)), ?_⟩
  intro x a hx
  have hj' : decodeNat (s x) = j a := Option.some.inj (k x a hx)
  dsimp only
  rw [frameLt_decode (h x a hx), ← hj']
  by_cases hi : decodeNat (s x) < (l a).length
  · simpa [hi, List.getD_eq_getElem _ _ hi] using frameAt_decode (h x a hx) hi
  · simp [hi]

variable {P Q : α → Prop}

private theorem Checks.congr (hp : Checks P) (he : ∀ a, P a ↔ Q a) : Checks Q :=
  (show P = Q from funext fun a => propext (he a)) ▸ hp

private theorem Checks.and (hp : Checks P) (hq : Checks Q) : Checks (fun a => P a ∧ Q a) := by
  obtain ⟨t, ht, h⟩ := hp
  obtain ⟨u, hu, k⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.and ht hu, fun x a hx => by simp [h x a hx, k x a hx]⟩

private theorem Checks.neg (hp : Checks P) : Checks (fun a => ¬ P a) := by
  obtain ⟨t, ht, h⟩ := hp
  refine ⟨_, polyNotB ht, fun x a hx => ?_⟩
  simp [← h x a hx]

private theorem Checks.imp (hp : Checks P) (hq : Checks Q) : Checks (fun a => P a → Q a) :=
  (hp.and hq.neg).neg.congr fun _ => by simp

private theorem Checks.or (hp : Checks P) (hq : Checks Q) : Checks (fun a => P a ∨ Q a) :=
  (hp.neg.imp hq).congr fun _ => by tauto

private theorem Checks.all {l : α → List β} {R : α → β → Prop} (hl : Reads l)
    (ht : Checks (fun p : α × β => R p.1 p.2)) : Checks (fun a => ∀ b ∈ l a, R a b) := by
  classical
  obtain ⟨r, hr, h⟩ := hl
  obtain ⟨t, ht, k⟩ := ht
  refine ⟨_, polyAllF (P := fun c b => t (delimit c ++ b))
    ((polyPack polyFirstFrame polyAfterFrame).comp ht) (polyDecode polyEncode) hr, ?_⟩
  intro x a hx
  rw [allF_decode (Q := fun b => decide (R a b)) (h x a hx) ?_]
  · simp
  · intro y b hy
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact k _ (a, b) (by simp [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      hx, hy])

private theorem Checks.any {l : α → List β} {R : α → β → Prop} (hl : Reads l)
    (ht : Checks (fun p : α × β => R p.1 p.2)) : Checks (fun a => ∃ b ∈ l a, R a b) :=
  (Checks.all (R := fun a b => ¬ R a b) hl ht.neg).neg.congr fun _ => by simp

variable {u v w : α → ℕ} {l : α → List β}

private theorem Checks.eq (hu : Reads u) (hv : Reads v) : Checks (fun a => u a = v a) := by
  obtain ⟨r, hr, h⟩ := hu
  obtain ⟨s, hs, k⟩ := hv
  refine ⟨_, polyNatEq hr hs, fun x a hx => ?_⟩
  rw [decide_eq_true_eq, show decodeNat (r x) = u a from Option.some.inj (h x a hx),
    show decodeNat (s x) = v a from Option.some.inj (k x a hx)]

private theorem Checks.lt (hu : Reads u) (hv : Reads v) : Checks (fun a => u a < v a) := by
  obtain ⟨r, hr, h⟩ := hu
  obtain ⟨s, hs, k⟩ := hv
  refine ⟨_, polyNatLt hr hs, fun x a hx => ?_⟩
  rw [decide_eq_true_eq, show decodeNat (r x) = u a from Option.some.inj (h x a hx),
    show decodeNat (s x) = v a from Option.some.inj (k x a hx)]

private theorem Checks.le (hu : Reads u) (hv : Reads v) : Checks (fun a => u a ≤ v a) :=
  (Checks.lt hv hu).neg.congr fun _ => not_lt

private theorem Checks.index (hu : Reads u) (hl : Reads l) :
    Checks (fun a => u a < (l a).length) := by
  obtain ⟨r, hr, h⟩ := hu
  obtain ⟨s, hs, k⟩ := hl
  refine ⟨_, polyFrameLt hr hs, fun x a hx => ?_⟩
  rw [frameLt_decode (k x a hx), decide_eq_true_eq,
    show decodeNat (r x) = u a from Option.some.inj (h x a hx)]

private theorem Checks.count (hl : Reads l) (hu : Reads u) :
    Checks (fun a => (l a).length = u a) := by
  obtain ⟨r, hr, h⟩ := hu
  obtain ⟨s, hs, k⟩ := hl
  refine ⟨_, polyFrameCountEq hr hs, fun x a hx => ?_⟩
  rw [frameCountEq_decode (k x a hx), decide_eq_true_eq,
    show decodeNat (r x) = u a from Option.some.inj (h x a hx)]

open Cslib.Complexity Karp FramedCNF in
private theorem Checks.add (hu : Reads u) (hv : Reads v) (hw : Reads w) :
    Checks (fun a => u a + v a = w a) := by
  obtain ⟨r, hr, h⟩ := hu
  obtain ⟨s, hs, k⟩ := hv
  obtain ⟨t, ht, m⟩ := hw
  have hn := NormalizeMachine.isPolyTime_normalizeNat
  have hsum := polyPack (ht.comp hn)
    (polyPack (hr.comp hn) ((hs.comp hn).comp StreamScan.polyDelimit))
  refine ⟨_, (StreamScan.polyPair hsum (polyConst [true, true])).comp isPolyTime_ssCheck, ?_⟩
  intro x a hx
  have hr' : decodeNat (r x) = u a := Option.some.inj (h x a hx)
  have hs' : decodeNat (s x) = v a := Option.some.inj (k x a hx)
  have ht' : decodeNat (t x) = w a := Option.some.inj (m x a hx)
  simpa [Function.comp_def, normalizeNat_eq_encode_decode, hr', hs', ht', encodeSS,
    SSVerify.pick] using SSVerify.ssCheck_encode [u a, v a] (w a) [true, true]

variable {f g : α → List ℕ}

private theorem Checks.mem (hu : Reads u) (hf : Reads f) : Checks (fun a => u a ∈ f a) := by
  apply (Checks.any (R := fun a b => u a = b) hf
    (Checks.eq hu.lift Reads.input.snd)).congr
  simp

private theorem Checks.subset (hf : Reads f) (hg : Reads g) :
    Checks (fun a => (f a).toFinset ⊆ (g a).toFinset) := by
  apply (Checks.all (R := fun a b => b ∈ g a) hf
    (Checks.mem Reads.input.snd hg.lift)).congr
  simp [Finset.subset_iff]

private theorem Checks.setEq (hf : Reads f) (hg : Reads g) :
    Checks (fun a => (f a).toFinset = (g a).toFinset) :=
  ((Checks.subset hf hg).and (Checks.subset hg hf)).congr fun _ =>
    Finset.Subset.antisymm_iff.symm

-- The min/max criterion also handles empty intervals, including zero processing times.
private theorem Checks.separate {p q : α → ℕ × ℕ} (hp : Reads p) (hq : Reads q) :
    Checks (fun a => Disjoint (Finset.Ico (p a).1 (p a).2) (Finset.Ico (q a).1 (q a).2)) := by
  apply (((Checks.le hp.snd hp.fst).or (Checks.le hp.snd hq.fst)).or
    ((Checks.le hq.snd hp.fst).or (Checks.le hq.snd hq.fst))).congr
  intro a
  rw [← Finset.disjoint_coe, Finset.coe_Ico, Finset.coe_Ico, Set.Ico_disjoint_Ico,
    min_le_iff, le_max_iff, le_max_iff]

end

/-! ### The certificate and its checks -/

private abbrev Table := List (List (ℕ × ℕ))
private abbrev Cert := List ℕ × Table

-- A missing entry denotes an empty interval. The sum check below makes that legal only for
-- a zero-duration task, so a verifier need not require a rectangular certificate.
private def cell (T : Table) (j s : ℕ) : ℕ × ℕ := (T.getD j []).getD s (0, 0)

private def Dimensions (i : MultipurposeFlowShopThreeJobsInstance) (L : List ℕ) : Prop :=
  (∀ k ∈ L, k = 0 ∨ ∃ p ∈ L, p + 1 = k) ∧
  (∃ n ∈ L, i.2.2.1.length = n) ∧
  ∃ r ∈ L, i.2.1.length = r ∧ ∀ row ∈ i.2.2.1, row.length = r

private def Scan (L : List ℕ) (n : ℕ) (P : ℕ → Prop) : Prop := ∀ k ∈ L, k < n → P k

private def Stages (i : MultipurposeFlowShopThreeJobsInstance) (L : List ℕ) : Prop :=
  i.1 = 3 ∧ 0 < i.2.1.length ∧ (∀ M ∈ i.2.1, ∀ k ∈ M, k < i.1) ∧
  Scan L i.2.1.length fun s => Scan L i.2.1.length fun t =>
    (i.2.1.getD s []).toFinset = (i.2.1.getD t []).toFinset → s = t

private def Tasks (i : MultipurposeFlowShopThreeJobsInstance) (c : Cert) : Prop :=
  Scan c.1 i.2.2.1.length fun j => Scan c.1 i.2.1.length fun s =>
    (cell c.2 j s).1 + (i.2.2.1.getD j []).getD s 0 = (cell c.2 j s).2 ∧
    (cell c.2 j s).2 ≤ i.2.2.2 ∧
    Scan c.1 i.2.2.1.length fun k => Scan c.1 i.2.1.length fun t =>
      (j = k ∧ s = t) ∨ ((j = k ∨ ∃ b ∈ i.2.1.getD s [], b ∈ i.2.1.getD t []) →
        Disjoint (Finset.Ico (cell c.2 j s).1 (cell c.2 j s).2)
          (Finset.Ico (cell c.2 k t).1 (cell c.2 k t).2))

private def Pass (i : MultipurposeFlowShopThreeJobsInstance) (c : Cert) : Prop :=
  Dimensions i c.1 ∧ Stages i c.1 ∧ Tasks i c

private theorem Checks.scan {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {L : α → List ℕ} {l : α → List β} {P : α → ℕ → Prop} (hL : Reads L) (hl : Reads l)
    (hp : Checks (fun p : α × ℕ => P p.1 p.2)) :
    Checks (fun a => Scan (L a) (l a).length (P a)) :=
  Checks.all (R := fun a k => k < (l a).length → P a k) hL
    ((Checks.index Reads.input.snd hl.lift).imp hp)

private abbrev Input := MultipurposeFlowShopThreeJobsInstance × Cert

private theorem checkDimensions : Checks (fun a : Input => Dimensions a.1 a.2.1) := by
  have hi := Reads.input (α := Input)
  have hL := hi.snd.fst
  have hj := hi.fst.snd.snd.fst
  have hs := hi.fst.snd.fst
  unfold Dimensions
  refine Checks.and (Checks.all hL ?_) (Checks.and (Checks.any hL ?_) (Checks.any hL ?_))
  · refine Checks.or (Checks.eq Reads.input.snd (Reads.const 0)) (Checks.any hL.lift ?_)
    exact Checks.add Reads.input.snd (Reads.const 1) Reads.input.fst.snd
  · exact Checks.count hj.lift Reads.input.snd
  · exact Checks.and (Checks.count hs.lift Reads.input.snd)
      (Checks.all hj.lift (Checks.count Reads.input.snd Reads.input.fst.snd))

private theorem checkStages : Checks (fun a : Input => Stages a.1 a.2.1) := by
  have hi := Reads.input (α := Input)
  have hL := hi.snd.fst
  have hs := hi.fst.snd.fst
  unfold Stages
  refine Checks.and (Checks.eq hi.fst.fst (Reads.const 3))
    (Checks.and (Checks.index (Reads.const 0) hs) (Checks.and ?_ ?_))
  · exact Checks.all hs
      (Checks.all Reads.input.snd (Checks.lt Reads.input.snd hi.fst.fst.lift.lift))
  · refine Checks.scan hL hs (Checks.scan hL.lift hs.lift ?_)
    have hp := Reads.input (α := (Input × ℕ) × ℕ)
    exact Checks.imp (Checks.setEq (hs.lift.lift.get hp.fst.snd []) (hs.lift.lift.get hp.snd []))
      (Checks.eq hp.fst.snd hp.snd)

private theorem checkTasks : Checks (fun a : Input => Tasks a.1 a.2) := by
  have hi := Reads.input (α := Input)
  have hL := hi.snd.fst
  have hj := hi.fst.snd.snd.fst
  have hs := hi.fst.snd.fst
  unfold Tasks
  refine Checks.scan hL hj (Checks.scan hL.lift hs.lift ?_)
  have hp := Reads.input (α := (Input × ℕ) × ℕ)
  have hcell := (hi.snd.snd.lift.lift.get hp.fst.snd []).get hp.snd (0, 0)
  have htime := (hj.lift.lift.get hp.fst.snd []).get hp.snd 0
  refine Checks.and (Checks.add hcell.fst htime hcell.snd)
    (Checks.and (Checks.le hcell.snd hi.fst.snd.snd.snd.lift.lift) ?_)
  refine Checks.scan hL.lift.lift hj.lift.lift (Checks.scan hL.lift.lift.lift hs.lift.lift.lift ?_)
  -- Each scan pairs its old input with its new index, here `((((a, j), s), k), t)`.
  have hq := Reads.input (α := (((Input × ℕ) × ℕ) × ℕ) × ℕ)
  have hfirst := hq.fst.fst
  have hbase := hfirst.fst.fst
  have hsame := Checks.eq hfirst.fst.snd hq.fst.snd
  have hμ := hbase.fst.snd.fst
  have hM := hμ.get hfirst.snd []
  have hN := hμ.get hq.snd []
  have hother := (hbase.snd.snd.get hq.fst.snd []).get hq.snd (0, 0)
  exact Checks.or (hsame.and (Checks.eq hfirst.snd hq.snd))
    (Checks.imp (Checks.or hsame (Checks.any hM (Checks.mem Reads.input.snd hN.lift)))
      (Checks.separate hcell.lift.lift hother))

/-! ### What a successful scan guarantees -/

private theorem scan_iff {L : List ℕ} {n : ℕ}
    (hd : ∀ k ∈ L, k = 0 ∨ ∃ p ∈ L, p + 1 = k) (hn : n ∈ L) (P : ℕ → Prop) :
    Scan L n P ↔ ∀ k : Fin n, P k := by
  refine ⟨fun h k => h k ?_ k.isLt, fun h k _ hk => h ⟨k, hk⟩⟩
  refine Nat.decreasingInduction (motive := fun j _ => j ∈ L) ?_ hn k.isLt.le
  intro j _ hj
  obtain ⟨p, hp, he⟩ := (hd _ hj).resolve_left (Nat.succ_ne_zero j)
  exact Nat.succ.inj he ▸ hp

private theorem stages_iff {i : MultipurposeFlowShopThreeJobsInstance} {L : List ℕ}
    (hd : Dimensions i L) : Stages i L ↔ WellFormed i := by
  obtain ⟨down, -, r, hr, rfl, rows⟩ := hd
  simp only [Stages, scan_iff down hr, WellFormed, and_iff_left rows, StagesWellFormed,
    List.length_pos_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro h s t he
    have hs : s.val < i.2.1.length := by simpa using s.isLt
    have ht : t.val < i.2.1.length := by simpa using t.isLt
    apply Fin.ext
    apply h ⟨_, hs⟩ ⟨_, ht⟩
    simpa only [List.getD_eq_getElem _ _ hs, List.getD_eq_getElem _ _ ht,
      List.getElem_map] using he
  · intro h s t he
    let s' : Fin (i.2.1.map List.toFinset).length := ⟨s, by simp⟩
    let t' : Fin (i.2.1.map List.toFinset).length := ⟨t, by simp⟩
    change s'.val = t'.val
    exact congrArg Fin.val (@h s' t' (by
      simpa only [s', t', List.getD_eq_getElem _ _ s.isLt, List.getD_eq_getElem _ _ t.isLt,
        List.getElem_map] using he))

private def start (i : MultipurposeFlowShopThreeJobsInstance) (c : Cert)
    (j : Job i) (s : Stage i) : ℕ := (cell c.2 j s).1

private def finish (i : MultipurposeFlowShopThreeJobsInstance) (c : Cert)
    (j : Job i) (s : Stage i) : ℕ := (cell c.2 j s).2

private theorem tasks_iff {i : MultipurposeFlowShopThreeJobsInstance} {c : Cert}
    (hd : Dimensions i c.1) : Tasks i c ↔
      (∀ j s, start i c j s + processingTime i j s = finish i c j s) ∧
      IsMPTOpenShopSchedule i.2.1 (processingTime i) (start i c) ∧
      ∀ j, completionTime (processingTime i) (start i c) j ≤ i.2.2.2 := by
  obtain ⟨down, ⟨n, hn, rfl⟩, r, hr, rfl, -⟩ := hd
  simp only [Tasks, scan_iff down hn, scan_iff down hr, List.getD_eq_getElem, Fin.isLt,
    completionTime, Finset.sup_le_iff, Finset.mem_univ, forall_const]
  constructor
  · intro h
    have he : ∀ j s, start i c j s + processingTime i j s = finish i c j s :=
      fun j s => (h j s).1
    refine ⟨he, ⟨?_, ?_⟩, fun j s => (he j s).le.trans (h j s).2.1⟩
    · intro j s t hst
      rw [he, he]
      exact ((h j s).2.2 j t |>.resolve_left (fun e => hst (Fin.ext e.2))) (.inl rfl)
    · intro j s k t hne hμ
      rw [he, he]
      exact ((h j s).2.2 k t |>.resolve_left (fun e =>
        hne (Prod.ext (Fin.ext e.1) (Fin.ext e.2)))) (.inr hμ)
  · rintro ⟨he, ⟨hjob, hmach⟩, hbound⟩ j s
    refine ⟨he j s, (he j s).ge.trans (hbound j s), fun k t => ?_⟩
    by_cases h : (j, s) = (k, t)
    · cases h
      exact .inl ⟨rfl, rfl⟩
    right
    change _ → Disjoint (Finset.Ico (start i c j s) (finish i c j s))
      (Finset.Ico (start i c k t) (finish i c k t))
    rw [← he, ← he]
    rintro (hjk | hμ)
    · obtain rfl := Fin.ext hjk
      exact hjob j s t (fun hst => h (by rw [hst]))
    · exact hmach j s k t h hμ

private def witness (i : MultipurposeFlowShopThreeJobsInstance) (σ : Job i → Stage i → ℕ) : Cert :=
  (List.range (max i.2.2.1.length i.2.1.length + 1),
    List.ofFn fun j => List.ofFn fun s => (σ j s, σ j s + processingTime i j s))

private theorem pass_witness {i : MultipurposeFlowShopThreeJobsInstance} (hw : WellFormed i)
    {σ : Job i → Stage i → ℕ} (hs : IsMPTOpenShopSchedule i.2.1 (processingTime i) σ)
    (hb : ∀ j, completionTime (processingTime i) σ j ≤ i.2.2.2) : Pass i (witness i σ) := by
  have hd : Dimensions i (witness i σ).1 := by
    refine ⟨?_, ⟨_, List.mem_range.mpr (Nat.lt_succ_of_le (le_max_left _ _)), rfl⟩,
      ⟨_, List.mem_range.mpr (Nat.lt_succ_of_le (le_max_right _ _)), rfl, hw.2.2⟩⟩
    rintro (_ | k) hk
    · exact .inl rfl
    · exact .inr ⟨k, List.mem_range.mpr (Nat.lt_of_succ_lt (List.mem_range.mp hk)), rfl⟩
  have hcell (j : Job i) (s : Stage i) :
      cell (witness i σ).2 j s = (σ j s, σ j s + processingTime i j s) := by
    unfold cell witness
    simp only [List.getD_eq_getElem, List.length_ofFn, Fin.isLt, List.getElem_ofFn, Fin.eta]
  have hstart : start i (witness i σ) = σ := by funext j s; simp [start, hcell]
  refine ⟨hd, (stages_iff hd).2 hw, (tasks_iff hd).2 ?_⟩
  rw [hstart]
  exact ⟨fun j s => by simp [finish, hcell], hs, hb⟩

/-! ### Bounding the certificate on the original input -/

private theorem length_ofFn_le {α : Type} [BitstringEncoding α] {n b : ℕ} (f : Fin n → α)
    (h : ∀ j, (bitEncode (f j)).length ≤ b) :
    (bitEncode (List.ofFn f)).length ≤ n * (2 * b + 1) := by
  let xs := ((List.ofFn f).map bitEncode).map delimit
  change xs.flatten.length ≤ _
  rw [List.length_flatten]
  have hs := List.sum_le_length_nsmul (xs.map List.length) (2 * b + 1) (by
    intro k hk
    simp only [xs, List.mem_map, List.mem_ofFn] at hk
    obtain ⟨_, ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hk
    rw [length_delimit]
    have := h j
    omega)
  simpa only [xs, List.length_map, List.length_ofFn, smul_eq_mul] using hs

private theorem witness_length {x : Bits} {i : MultipurposeFlowShopThreeJobsInstance}
    (hx : bitDecode x = some i) {σ : Job i → Stage i → ℕ}
    (hb : ∀ j, completionTime (processingTime i) σ j ≤ i.2.2.2) :
    (bitEncode (witness i σ)).length ≤ 26 * (x.length + 1) ^ 3 := by
  let y := x.length + 1
  have h₁ := (decode_pair_fields hx).2
  have h₂ := (decode_pair_fields h₁).2
  have hn : i.2.2.1.length ≤ x.length :=
    (decoded_fst_list_length_le h₂).trans
      ((length_afterFrame_le _).trans (length_afterFrame_le _))
  have hr : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have hK : i.2.2.2.size ≤ y := by
    have hk : decodeNat (afterFrame (afterFrame (afterFrame x))) = i.2.2.2 :=
      Option.some.inj (decode_pair_fields h₂).2
    have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le
      (afterFrame (afterFrame (afterFrame x)))
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, hk,
      BinaryNatEncoding.length_encodeNat] at h
    exact h.trans (Nat.add_le_add_right ((length_afterFrame_le _).trans
      ((length_afterFrame_le _).trans (length_afterFrame_le _))) 1)
  have hentry (j : Job i) (s : Stage i) :
      (bitEncode (σ j s, σ j s + processingTime i j s)).length ≤ 3 * y + 1 := by
    have he : σ j s + processingTime i j s ≤ i.2.2.2 :=
      (Finset.le_sup (f := fun t => σ j t + processingTime i j t) (Finset.mem_univ s)).trans (hb j)
    have hend := (Nat.size_le_size he).trans hK
    have hstart := (Nat.size_le_size (Nat.le_add_right _ _)).trans hend
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    dsimp only
    omega
  have htable : (bitEncode (witness i σ).2).length ≤
      y * (2 * (y * (2 * (3 * y + 1) + 1)) + 1) := by
    apply (length_ofFn_le _ (fun j => length_ofFn_le _ (hentry j))).trans
    have hn' : i.2.2.1.length ≤ y := hn.trans (Nat.le_succ _)
    have hr' : i.2.1.length ≤ y := hr.trans (Nat.le_succ _)
    gcongr
  have hidx : (bitEncode (witness i σ).1).length ≤ y * (2 * y + 1) := by
    have hm := Nat.succ_le_succ (max_le hn hr)
    exact bounded_nat_list_encode_length_le _ _
      (by simpa only [witness, List.length_range] using hm)
      (fun j hj => (List.mem_range.mp hj).trans_le hm)
  change (delimit (bitEncode (witness i σ).1) ++ bitEncode (witness i σ).2).length ≤ 26 * y ^ 3
  rw [List.length_append, length_delimit]
  have hy : 1 ≤ y := Nat.succ_pos _
  have hsq := Nat.le_mul_of_pos_right y hy
  have hcu := Nat.le_mul_of_pos_right (y * y) hy
  nlinarith

/-! ### From the checks to a polynomial-time verifier on all bit strings -/

private theorem verifier : ∃ V : Bits × Bits → Bool, IsPolyTime V ∧ ∀ x w,
    V (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Pass i c := by
  have hp : Checks (fun a : Input => Pass a.1 a.2) :=
    checkDimensions.and (checkStages.and checkTasks)
  obtain ⟨t, ht, h⟩ := hp
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hll := polyDecodable_list hl
  have hd : PolyDecodable Input := polyDecodable_prod
    (polyDecodable_prod hn (polyDecodable_prod hll (polyDecodable_prod hll hn)))
    (polyDecodable_prod hl (polyDecodable_list (polyDecodable_list (polyDecodable_prod hn hn))))
  let test := fun z => (bitDecode (α := Input) z).isSome && t z
  refine ⟨fun p => test (delimit p.1 ++ p.2), ?_, ?_⟩
  · have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
    have hr := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
    apply polyFromRaw (IsPolyTime.combine Bool.and (hd _ hr) (hr.comp ht))
    rintro ⟨x, w⟩
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [test, he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      StreamScan.unframeBits_encode]
  · intro x w
    simp only [test, Bool.and_eq_true, Option.isSome_iff_exists]
    constructor
    · rintro ⟨⟨⟨i, c⟩, he⟩, ht'⟩
      obtain ⟨hx, hw⟩ := decode_pair_fields he
      exact ⟨i, c, by simpa using hx, by simpa using hw, (h _ _ he).1 ht'⟩
    · rintro ⟨i, c, hx, hw, hp⟩
      have he : bitDecode (α := Input) (delimit x ++ w) = some (i, c) := by
        rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
        simp [hx, hw]
      exact ⟨⟨_, he⟩, (h _ _ he).2 hp⟩

/-- **`OMPT3||C_max` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem multiprocessorTaskOpenShopThreeMachines_mem_NP :
    multiprocessorTaskOpenShopThreeMachinesDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨V, hV, hv⟩ := verifier
  refine ⟨Polynomial.C 26 * (Polynomial.X + 1) ^ 3, V, hV, fun x => ?_⟩
  constructor
  · cases hx : bitDecode (α := MultipurposeFlowShopThreeJobsInstance) x with
    | none => simp [multiprocessorTaskOpenShopThreeMachinesDec, hx]
    | some i =>
      simp only [multiprocessorTaskOpenShopThreeMachinesDec, hx, decide_eq_true_eq]
      rintro ⟨hw, σ, hs, hb⟩
      refine ⟨bitEncode (witness i σ), by simpa using witness_length hx hb, (hv _ _).2 ?_⟩
      exact ⟨i, _, hx, bitDecode_bitEncode _, pass_witness hw hs hb⟩
  · rintro ⟨w, -, hw⟩
    obtain ⟨i, c, hx, -, hd, hs, ht⟩ := (hv x w).1 hw
    simp only [multiprocessorTaskOpenShopThreeMachinesDec, hx, decide_eq_true_eq]
    exact ⟨(stages_iff hd).1 hs, start i c, ((tasks_iff hd).1 ht).2⟩

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopThreeMachines
