/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.OfFn

/-!
# Three-machine robot flow shop with a bound on the weight of late jobs

Count occupied time slots before each start to remove global idle time. This is only an
existence argument: the verifier never enumerates the slots of a binary duration. It checks
transport disjointness by endpoint comparisons, treating empty intervals separately.

A table gives five starts and a running charge for each job, with one extra row for the final
charge. A list of indices drives both the individual checks and the all-pairs check. Requiring
zero and closure under successor up to the job count guarantees coverage. Extra or repeated
indices cannot change the schedule because every lookup uses the index, not the job data.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedLateJobs

open RobotFlowShopThreeMachinesWeightedTardiness
open MetaMathlibExt BitstringEncoding Computability Finset
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open MinimumEquivalentDigraph (size_decodeNat_le)

private abbrev Input := RobotFlowShopThreeMachinesWeightedTardinessInstance
private abbrev Data := ℕ × ℕ × ℕ × ℕ
private abbrev Bits := List Bool
private abbrev Cert := List ℕ × List (List ℕ)

private def separate (s d t u : ℕ) : Bool :=
  decide (d = 0) || decide (u = 0) || !decide (t < s + d) || !decide (s < t + u)

private theorem separate_iff (s d t u : ℕ) :
    separate s d t u = true ↔ Disjoint (Ico s (s + d)) (Ico t (t + u)) := by
  simp only [separate, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, disjoint_left, mem_Ico]
  constructor
  · intro h z hz hz'; omega
  · intro h
    by_contra! hn
    exact h (a := max s t) (by omega) (by omega)

private def charge (d : Data) (f : ℕ) := if d.2.2.1 < f + 1 then d.2.2.2 else 0

private def bill (i : Input) (f : Job i → ℕ) (m : ℕ) :=
  ∑ j ∈ univ.filter (fun j : Job i => j.val < m), charge (i.1.get j) (f j)

private theorem bill_end (i : Input) (f : Job i → ℕ) :
    bill i f i.1.length =
      ∑ j ∈ univ.filter (fun j => (i.1.get j).2.2.1 < f j + 1), (i.1.get j).2.2.2 := by
  simp [bill, Finset.sum_filter, charge]

private theorem bill_step (i : Input) (f : Job i → ℕ) (j : Job i) :
    bill i f (j.val + 1) = bill i f j.val + charge (i.1.get j) (f j) := by
  have h : univ.filter (fun k : Job i => k.val < j.val + 1) =
      insert j (univ.filter fun k => k.val < j.val) := by
    ext k
    simp only [mem_insert, mem_filter, mem_univ, true_and, Fin.ext_iff]
    omega
  unfold bill
  rw [h, sum_insert (by simp), add_comm]

/-! ### Compressing a schedule -/

private def rank (s : Finset ℕ) (t : ℕ) := (s ∩ range t).card

private theorem rank_gap {s : Finset ℕ} {a d b : ℕ} (ha : Ico a (a + d) ⊆ s)
    (hab : a + d ≤ b) : rank s a + d ≤ rank s b := by
  have hd : Disjoint (s ∩ range a) (Ico a (a + d)) := by
    simp only [disjoint_left, mem_inter, mem_range, mem_Ico]; intro; omega
  have hs : (s ∩ range a) ∪ Ico a (a + d) ⊆ s ∩ range b := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact mem_inter.mpr ⟨(mem_inter.mp h).1, range_mono (by omega) (mem_inter.mp h).2⟩
    · exact mem_inter.mpr ⟨ha h, mem_range.mpr ((mem_Ico.mp h).2.trans_le hab)⟩
  simpa only [card_union_of_disjoint hd, Nat.card_Ico, Nat.add_sub_cancel_left, rank]
    using card_le_card hs

private theorem rank_transport {s : Finset ℕ} {a d b u : ℕ} (ha : Ico a (a + d) ⊆ s)
    (hb : Ico b (b + u) ⊆ s) (h : Disjoint (Ico a (a + d)) (Ico b (b + u))) :
    Disjoint (Ico (rank s a) (rank s a + d)) (Ico (rank s b) (rank s b + u)) := by
  rw [← separate_iff] at h ⊢
  simp only [separate, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt] at h ⊢
  exact h.imp (fun h => h.imp_right (rank_gap ha)) (rank_gap hb)

private theorem compact {i : Input} (h : RobotFlowShopThreeMachinesWeightedLateJobsFeasible i)
    {M : ℕ} (hm : ∀ j : Job i, (i.1.get j).1 ≤ M ∧ (i.1.get j).2.1 ≤ M) :
    ∃ a b c e f, IsRobotSchedule i a b c e f ∧ bill i f i.1.length ≤ i.2 ∧
      ∀ j, f j ≤ i.1.length * (3 + M + M) := by
  obtain ⟨a, b, c, e, f, ⟨flow, ia, ic, injF, bb, ee, be⟩, budget⟩ := h
  let blocks (j : Job i) := ({a j, c j, f j} : Finset ℕ) ∪ Ico (b j) (b j + (i.1.get j).1) ∪
    Ico (e j) (e j + (i.1.get j).2.1)
  let s := univ.biUnion blocks
  have incl (j : Job i) : blocks j ⊆ s := fun _ hx => mem_biUnion.mpr ⟨j, mem_univ _, hx⟩
  have hb (j : Job i) : Ico (b j) (b j + (i.1.get j).1) ⊆ s :=
    fun _ h => incl j (mem_union_left _ (mem_union_right _ h))
  have he (j : Job i) : Ico (e j) (e j + (i.1.get j).2.1) ⊆ s :=
    fun _ h => incl j (mem_union_right _ h)
  have op (g : Job i → ℕ) (hg : ∀ j, g j ∈ blocks j) (j : Job i) : Ico (g j) (g j + 1) ⊆ s := by
    intro k hk
    have := mem_Ico.mp hk
    obtain rfl : k = g j := by omega
    exact incl j (hg j)
  have ha := op a (by simp [blocks])
  have hc := op c (by simp [blocks])
  have hf := op f (by simp [blocks])
  have inj {g : Job i → ℕ} (hg : Function.Injective g)
      (hs : ∀ j, Ico (g j) (g j + 1) ⊆ s) : Function.Injective (rank s ∘ g) := by
    intro j k hjk
    change rank s (g j) = rank s (g k) at hjk
    apply hg
    rcases lt_trichotomy (g j) (g k) with h | h | h
    · have := rank_gap (hs j) h; omega
    · exact h
    · have := rank_gap (hs k) h; omega
  refine ⟨rank s ∘ a, rank s ∘ b, rank s ∘ c, rank s ∘ e, rank s ∘ f,
    ⟨fun j => ⟨rank_gap (ha j) (flow j).1, rank_gap (hb j) (flow j).2.1,
      rank_gap (hc j) (flow j).2.2.1, rank_gap (he j) (flow j).2.2.2⟩,
      inj ia ha, inj ic hc, inj injF hf, fun j k h => rank_transport (hb j) (hb k) (bb j k h),
      fun j k h => rank_transport (he j) (he k) (ee j k h),
      fun j k => rank_transport (hb j) (he k) (be j k)⟩, ?_, ?_⟩
  · rw [bill_end]
    refine le_trans (sum_le_sum_of_subset ?_) budget
    intro j hj
    have hle : rank s (f j) ≤ f j := by
      unfold rank
      exact (card_le_card inter_subset_right).trans (card_range _).le
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.trans_le (Nat.succ_le_succ hle)⟩
  · intro j
    unfold rank
    refine (card_le_card inter_subset_left).trans (card_biUnion_le.trans ?_)
    have hblock (k : Job i) : (blocks k).card ≤ 3 + M + M := by
      refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
        (Nat.add_le_add ?_ ?_)) ?_)
      · exact (card_insert_le _ _).trans (Nat.succ_le_succ
          ((card_insert_le _ _).trans (by simp)))
      · simpa using (hm k).1
      · simpa using (hm k).2
    simpa [Job] using sum_le_sum (s := univ) (fun k _ => hblock k)

/-! ### Local tests and their meaning -/

private structure Row where
  a : ℕ
  b : ℕ
  c : ℕ
  e : ℕ
  f : ℕ
  paid : ℕ

private def valid (d : Data) (r : Row) (p : ℕ) : Bool :=
  decide (r.a < r.b) && (!decide (r.c < r.b + d.1) && (decide (r.c < r.e) &&
    (!decide (r.f < r.e + d.2.1) && decide (r.paid + charge d r.f = p))))

private def compatible (j k : ℕ) (d g : Data) (r t : Row) : Bool :=
  separate r.b d.1 t.e g.2.1 && (decide (j = k) ||
    (!decide (r.a = t.a) && (!decide (r.c = t.c) && (!decide (r.f = t.f) &&
      (separate r.b d.1 t.b g.1 && separate r.e d.2.1 t.e g.2.1)))))

private def Spec (i : Input) (r : ℕ → Row) : Prop :=
  (r i.1.length).paid ≤ i.2 ∧ ∀ j : Job i,
    valid (i.1.get j) (r j) (r (j.val + 1)).paid = true ∧
    ∀ k : Job i, compatible j k (i.1.get j) (i.1.get k) (r j) (r k) = true

private theorem feasible {i : Input} {r : ℕ → Row} (h : Spec i r) :
    RobotFlowShopThreeMachinesWeightedLateJobsFeasible i := by
  have hv j := (h.2 j).1
  have hp j k := (h.2 j).2 k
  simp only [valid, compatible, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, not_lt, separate_iff] at hv hp
  have off (j k : Job i) (hne : j ≠ k) := (hp j k).2.resolve_left (mt Fin.ext hne)
  let f (j : Job i) := (r j).f
  refine ⟨fun j => (r j).a, fun j => (r j).b, fun j => (r j).c, fun j => (r j).e, f,
    ⟨fun j => ⟨(hv j).1, (hv j).2.1, (hv j).2.2.1, (hv j).2.2.2.1⟩,
      fun j k he => Classical.byContradiction fun hn => (off j k hn).1 he,
      fun j k he => Classical.byContradiction fun hn => (off j k hn).2.1 he,
      fun j k he => Classical.byContradiction fun hn => (off j k hn).2.2.1 he,
      fun j k hn => (off j k hn).2.2.2.1, fun j k hn => (off j k hn).2.2.2.2,
      fun j k => (hp j k).1⟩, ?_⟩
  -- No initial charge check is necessary: any surplus only increases the final charge.
  have lower (m : ℕ) (hm : m ≤ i.1.length) : bill i f m ≤ (r m).paid := by
    induction m with
    | zero => simp [bill]
    | succ m ih =>
      let j : Job i := ⟨m, hm⟩
      rw [bill_step i f j, ← (hv j).2.2.2.2]
      exact Nat.add_le_add_right (ih (by omega)) _
  rw [← bill_end]
  exact (lower _ le_rfl).trans h.1

private def records (i : Input) (a b c e f : Job i → ℕ) (m : ℕ) : Row :=
  if h : m < i.1.length then
    let j : Job i := ⟨m, h⟩
    ⟨a j, b j, c j, e j, f j, bill i f m⟩
  else ⟨0, 0, 0, 0, 0, bill i f m⟩

private theorem records_spec {i : Input} {a b c e f : Job i → ℕ}
    (hs : IsRobotSchedule i a b c e f) (hk : bill i f i.1.length ≤ i.2) :
    Spec i (records i a b c e f) := by
  obtain ⟨flow, ia, ic, hf, bb, ee, be⟩ := hs
  have paid (m : ℕ) : (records i a b c e f m).paid = bill i f m := by
    unfold records; split <;> rfl
  refine ⟨by rwa [paid], fun j => ⟨?_, fun k => ?_⟩⟩
  · rw [paid, bill_step]
    simp only [valid, records, dite_eq_left j.isLt, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    exact ⟨(flow j).1, (flow j).2.1, (flow j).2.2.1, (flow j).2.2.2, trivial⟩
  · simp only [compatible, records, dite_eq_left j.isLt, dite_eq_left k.isLt, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
      separate_iff]
    refine ⟨be j k, or_iff_not_imp_left.mpr fun h => ?_⟩
    have hn : j ≠ k := fun he => h (congrArg Fin.val he)
    exact ⟨ia.ne hn, ic.ne hn, hf.ne hn, bb j k hn, ee j k hn⟩

/-! ### Checking the decoded table -/

-- Missing cells read as zero, both in the local tests and in the extracted schedule.
private def readRow (t : List (List ℕ)) (j : ℕ) : Row :=
  let l := t.getD j []
  ⟨l.getD 0 0, l.getD 1 0, l.getD 2 0, l.getD 3 0, l.getD 4 0, l.getD 5 0⟩

private def check (i : Input) (c : Cert) : Prop :=
  (∀ j ∈ c.1, i.1.length ≤ j → (readRow c.2 j).paid ≤ i.2) ∧
  0 ∈ c.1 ∧ ∀ j ∈ c.1, j < i.1.length → j + 1 ∈ c.1 ∧
    valid (i.1.getD j default) (readRow c.2 j) (readRow c.2 (j + 1)).paid = true ∧
    ∀ k ∈ c.1, k < i.1.length → compatible j k (i.1.getD j default) (i.1.getD k default)
      (readRow c.2 j) (readRow c.2 k) = true

-- Executable form of the same checks for concrete certificates.
private def verify (q : Bits × Bits) : Bool :=
  match bitDecode q.1, bitDecode q.2 with
  | some i, some c => @decide (check i c) (by unfold check; infer_instance)
  | _, _ => false

private theorem sound {i : Input} {c : Cert} (h : check i c) :
    RobotFlowShopThreeMachinesWeightedLateJobsFeasible i := by
  rw [check, ← every_iff] at h
  obtain ⟨hend, cover, step⟩ := h
  refine feasible (r := readRow c.2) ⟨hend _ (cover _ le_rfl) le_rfl, fun j => ?_⟩
  obtain ⟨hv, hp⟩ := step j j.isLt
  rw [List.getD_eq_getElem _ _ j.isLt] at hv hp
  refine ⟨hv, fun k => ?_⟩
  simpa only [List.getD_eq_getElem _ _ k.isLt, List.get_eq_getElem] using
    hp k (cover _ k.isLt.le) k.isLt

/-! ### Writing a certificate -/

private def fields (r : Row) := [r.a, r.b, r.c, r.e, r.f, r.paid]

private def rows (n : ℕ) (r : ℕ → Row) := List.ofFn fun j : Fin (n + 1) => fields (r j)

private def certificate (n : ℕ) (r : ℕ → Row) : Cert := (List.range (n + 1), rows n r)

private def witness (n : ℕ) (r : ℕ → Row) := bitEncode (certificate n r)

private theorem read_back {n j : ℕ} (r : ℕ → Row) (hj : j ≤ n) :
    readRow (rows n r) j = r j := by
  have hl : j < (rows n r).length := by simpa [rows] using hj
  have he : (rows n r).getD j [] = fields (r j) := by
    rw [List.getD_eq_getElem _ _ hl]
    simp only [rows, List.getElem_ofFn]
  rw [readRow, he]
  rfl

private theorem complete {i : Input} {r : ℕ → Row} (hr : Spec i r) :
    check i (certificate i.1.length r) := by
  rw [check, ← every_iff]
  simp only [certificate, Every, List.mem_range, Nat.lt_succ_iff]
  refine ⟨fun j hj h => ?_, fun _ h => h, fun j hj => ?_⟩
  · rw [le_antisymm hj h, read_back r le_rfl]
    exact hr.1
  · rw [List.getD_eq_getElem _ _ hj, read_back r hj.le, read_back r hj]
    refine ⟨(hr.2 ⟨j, hj⟩).1, fun k _ hk => ?_⟩
    rw [List.getD_eq_getElem _ _ hk, read_back r hk.le]
    exact (hr.2 ⟨j, hj⟩).2 ⟨k, hk⟩

/-! ### Polynomial time on decoded inputs -/

private theorem testSeparate {Γ : Type} [enc : BitstringEncoding Γ] {a d b u : Γ → ℕ}
    (ha : Readable a) (hd : Readable d) (hb : Readable b) (hu : Readable u) :
    Test fun x => separate (a x) (d x) (b x) (u x) = true := by
  simp only [separate, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, not_lt]
  exact (((Test.eq hd (.const 0)).or (Test.eq hu (.const 0))).or
    (Test.le (ha.add hd) hb)).or (Test.le (hb.add hu) ha)

private theorem checkPoly : Test fun z : Input × Cert => check z.1 z.2 := by
  have h := Readable.input (Γ := Input × Cert)
  have jobs := h.fst.fst
  have tags := h.snd.fst
  have j := (Readable.input (Γ := (Input × Cert) × ℕ)).snd
  have d := jobs.lift.get j default
  have r := h.snd.snd.lift.get j []
  have cell (n : ℕ) := r.get (.const n) 0
  simp only [check, ← every_iff]
  refine Test.and (Test.all tags ((Test.le jobs.len.lift j).imp (Test.le (cell 5) h.fst.snd.lift)))
    (Test.every tags jobs.len (Test.and ?_ (Test.all tags.lift ?_)))
  · have paid := (h.snd.snd.lift.get (j.add (.const 1)) []).get (.const 5) 0
    have late := Test.lt d.snd.snd.fst ((cell 4).add (.const 1))
    simp only [valid, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, not_lt, charge, add_ite, ite_eq_iff, Nat.add_zero]
    exact (Test.lt (cell 0) (cell 1)).and ((Test.le ((cell 1).add d.fst) (cell 2)).and
      ((Test.lt (cell 2) (cell 3)).and ((Test.le ((cell 3).add d.snd.fst) (cell 4)).and
        ((late.and (Test.eq ((cell 5).add d.snd.snd.snd) paid)).or
          ((Test.le ((cell 4).add (.const 1)) d.snd.snd.fst).and (Test.eq (cell 5) paid))))))
  · have k := (Readable.input (Γ := ((Input × Cert) × ℕ) × ℕ)).snd
    have g := jobs.lift.lift.get k default
    have t := h.snd.snd.lift.lift.get k []
    have other (n : ℕ) := t.get (.const n) 0
    have diff (n : ℕ) := (Test.eq (cell n).lift (other n)).not
    simp only [compatible, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not]
    exact (Test.lt k jobs.len.lift.lift).imp
      ((testSeparate (cell 1).lift d.fst.lift (other 3) g.snd.fst).and
        ((Test.eq j.lift k).or ((diff 0).and ((diff 2).and ((diff 4).and
          ((testSeparate (cell 1).lift d.fst.lift (other 1) g.fst).and
            (testSeparate (cell 3).lift d.snd.fst.lift (other 3) g.snd.fst)))))))

/-! ### Bit bounds -/

private theorem small_records {x : Bits} {i : Input} (hx : bitDecode x = some i)
    (h : RobotFlowShopThreeMachinesWeightedLateJobsFeasible i) :
    ∃ r, Spec i r ∧ ∀ m, ∀ v ∈ fields (r m), v.size ≤ 2 * x.length + 4 := by
  obtain ⟨hl, hk'⟩ := decode_pair_fields hx
  have frame := length_frames x
  have hk : i.2.size ≤ x.length + 1 := by
    have hsize := size_decodeNat_le (afterFrame x)
    rw [Option.some.inj hk'] at hsize
    omega
  have hd (j : Job i) : (i.1.get j).1 ≤ 2 ^ (x.length + 1) ∧
      (i.1.get j).2.1 ≤ 2 ^ (x.length + 1) := by
    let cost (d : Data) := max d.1.size d.2.1.size - 1
    have hsum := sum_le_of_decode cost (by
      intro p d hd
      have h₁ := size_decodeNat_le (firstFrame p)
      have h₂ := size_decodeNat_le (firstFrame (afterFrame p))
      rw [Option.some.inj (decode_pair_fields hd).1] at h₁
      rw [Option.some.inj (decode_pair_fields (decode_pair_fields hd).2).1] at h₂
      have := length_frames p
      have := length_frames (afterFrame p)
      exact Nat.sub_le_iff_le_add.mpr (max_le (h₁.trans (by omega)) (h₂.trans (by omega)))) hl
    have hj := (List.le_sum_of_mem (List.mem_map_of_mem (f := cost) (i.1.get_mem j))).trans hsum
    unfold cost at hj
    exact ⟨(Nat.size_le.mp (by omega)).le, (Nat.size_le.mp (by omega)).le⟩
  obtain ⟨a, b, c, e, f, hs, hb, hf⟩ := compact h hd
  have hn := decoded_fst_list_length_le hx
  have hf' (j : Job i) : (f j).size ≤ 2 * x.length + 4 := by
    refine Nat.size_le.mpr ((hf j).trans_lt ?_)
    rw [show 2 * x.length + 4 = x.length + (x.length + 1 + 3) by omega,
      Nat.pow_add 2 x.length (x.length + 1 + 3), Nat.pow_add 2 (x.length + 1) 3]
    have hp : 0 < 2 ^ (x.length + 1) := Nat.two_pow_pos _
    exact (Nat.mul_lt_mul_of_pos_right (hn.trans_lt Nat.lt_two_pow_self) (by omega)).trans_le
      (Nat.mul_le_mul_left _ (by omega))
  refine ⟨_, records_spec hs hb, ?_⟩
  intro m v hv
  have hbill : bill i f m ≤ bill i f i.1.length := by
    apply sum_le_sum_of_subset
    intro j hj
    exact mem_filter.mpr ⟨(mem_filter.mp hj).1, j.isLt⟩
  have hp := (Nat.size_le_size (hbill.trans hb)).trans hk
  unfold records at hv
  split at hv
  · rename_i hm
    let j : Job i := ⟨m, hm⟩
    have flow := hs.1 j
    have hsize (u : ℕ) (hu : u ≤ f j) := (Nat.size_le_size hu).trans (hf' j)
    change v ∈ [a j, b j, c j, e j, f j, bill i f m] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsize _ (by omega)
    · exact hsize _ (by omega)
    · exact hsize _ (by omega)
    · exact hsize _ (by omega)
    · exact hf' j
    · omega
  · have hv' : v = 0 ∨ v = bill i f m := by simpa [fields] using hv
    rcases hv' with rfl | rfl
    · simp
    · omega

private theorem witness_length {n m : ℕ} (hn : n ≤ m) {r : ℕ → Row}
    (hr : ∀ j, ∀ v ∈ fields (r j), v.size ≤ 2 * m + 4) :
    (bitEncode (certificate n r)).length ≤ 2 * ((m + 1) * (2 * (m + 1) + 1)) + 1 +
      (m + 1) * (2 * (6 * (2 * (2 * m + 4) + 1)) + 1) := by
  rw [certificate, Cslib.Complexity.PolyTimeKit.length_bitEncode_prod]
  refine Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _) ?_
  · exact bounded_nat_list_encode_length_le _ _ (by simpa using hn)
      (fun j hj => (List.mem_range.mp hj).trans_le (Nat.succ_le_succ hn))
  · refine list_bound (l := rows n r) (m := m + 1) (a := 6 * (2 * (2 * m + 4) + 1))
      (by simpa [rows] using hn) ?_
    rw [rows, List.forall_mem_ofFn_iff]
    intro j
    simpa [fields] using list_nat_encode_length_le _ _ (hr j)

/-- **ROBOT FLOW SHOP, WEIGHTED NUMBER OF LATE JOBS `F3;R1|p_ij=1;t_ik|Σw_iU_i` belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem robotFlowShopThreeMachinesWeightedLateJobs_mem_NP :
    robotFlowShopThreeMachinesWeightedLateJobsDec ∈ Cslib.Complexity.NP := by
  classical
  have n := polyDecodable_nat
  have hi : PolyDecodable Input := polyDecodable_prod (polyDecodable_list
    (polyDecodable_prod n (polyDecodable_prod n (polyDecodable_prod n n)))) n
  have hc : PolyDecodable Cert := polyDecodable_prod (polyDecodable_list n)
    (polyDecodable_list (polyDecodable_list n))
  open Polynomial in
    refine DecodedInputTests.mem_NP_of_checks
      (good := RobotFlowShopThreeMachinesWeightedLateJobsFeasible) (check := check)
      hi hc (C 2 * ((X + 1) * (C 2 * (X + 1) + 1)) + 1 +
        (X + 1) * (C 2 * (C 6 * (C 2 * (C 2 * X + C 4) + 1)) + 1))
      (fun x => ?_) checkPoly (fun _ _ h => sound h) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := Input) x <;> simp [robotFlowShopThreeMachinesWeightedLateJobsDec, hx]
  · obtain ⟨r, hr, hb⟩ := small_records hx h
    exact ⟨certificate i.1.length r, complete hr,
      by simpa using witness_length (decoded_fst_list_length_le hx) hb⟩

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedLateJobs
