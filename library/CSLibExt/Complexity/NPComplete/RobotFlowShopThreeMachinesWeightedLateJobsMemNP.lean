/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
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
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory Finset
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Input := RobotFlowShopThreeMachinesWeightedTardinessInstance
private abbrev Data := ℕ × ℕ × ℕ × ℕ
private abbrev Bits := List Bool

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

/-! ### Reading the instance and certificate -/

private def jobs (s : Bits) := firstFrame (firstFrame s)
private def tags (s : Bits) := firstFrame (afterFrame s)
private def table (s : Bits) := afterFrame (afterFrame s)

private def dataAt (s : Bits) (j : ℕ) : Data :=
  let d := frameAt (encodeNat j) (jobs s)
  let rest := afterFrame (afterFrame d)
  (decodeNat (firstFrame d), decodeNat (firstFrame (afterFrame d)),
    decodeNat (firstFrame rest), decodeNat (afterFrame rest))

-- The table need not decode canonically, or even have the right shape. Missing cells read
-- as zero, and the same total lookup supplies both the local tests and the extracted schedule.
private def readRow (t : Bits) (j : ℕ) : Row :=
  let cell (k : ℕ) := decodeNat (frameAt (encodeNat k) (frameAt (encodeNat j) t))
  ⟨cell 0, cell 1, cell 2, cell 3, cell 4, cell 5⟩

private def present (ts : Bits) (j : ℕ) :=
  anyF (fun a b => decide (decodeNat a = decodeNat b)) (encodeNat j) ts

private def pairTest (z b : Bits) :=
  let s := firstFrame z
  let j := decodeNat (afterFrame z)
  let k := decodeNat b
  !frameLt (encodeNat k) (jobs s) ||
    compatible j k (dataAt s j) (dataAt s k) (readRow (table s) j) (readRow (table s) k)

private def step (s : Bits) (j : ℕ) :=
  if frameLt (encodeNat j) (jobs s) then
    present (tags s) (j + 1) &&
      (valid (dataAt s j) (readRow (table s) j) (readRow (table s) (j + 1)).paid &&
        allF pairTest (delimit s ++ encodeNat j) (tags s))
  else !decide (decodeNat (afterFrame (firstFrame s)) < (readRow (table s) j).paid)

private def check (s : Bits) :=
  (bitDecode (α := List ℕ) (tags s)).isSome &&
    (present (tags s) 0 && allF (fun c b => step c (decodeNat b)) s (tags s))

private def verify (q : Bits × Bits) :=
  (bitDecode (α := Input) q.1).isSome && check (delimit q.1 ++ q.2)

private theorem present_iff {ts : Bits} {l : List ℕ} (ht : bitDecode ts = some l) (j : ℕ) :
    present ts j = true ↔ j ∈ l := by
  unfold present
  rw [anyF_decode (Q := fun k => decide (j = k)) ht (fun b k hk => by
    simp only [decode_encodeNat, show decodeNat b = k from Option.some.inj hk])]
  simp

private theorem dataAt_eq {s : Bits} {i : Input} (hx : bitDecode (firstFrame s) = some i)
    (j : Job i) : dataAt s j = i.1.get j := by
  have hj : decodeNat (encodeNat j) < i.1.length := by simp
  have hd := frameAt_decode (decode_pair_fields hx).1 hj
  simp only [decode_encodeNat, ← List.get_eq_getElem] at hd
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hd
  obtain ⟨h₃, h₄⟩ := decode_pair_fields h₂
  obtain ⟨h₅, h₆⟩ := decode_pair_fields h₄
  exact Prod.ext (Option.some.inj h₁) (Prod.ext (Option.some.inj h₃)
    (Prod.ext (Option.some.inj h₅) (Option.some.inj h₆)))

private theorem inRange {s : Bits} {i : Input} (hx : bitDecode (firstFrame s) = some i) (j : ℕ) :
    frameLt (encodeNat j) (jobs s) = true ↔ j < i.1.length := by
  simp [jobs, frameLt_decode (decode_pair_fields hx).1]

private theorem step_job {s : Bits} {i : Input} (hx : bitDecode (firstFrame s) = some i)
    {l : List ℕ} (ht : bitDecode (tags s) = some l) (j : Job i) :
    step s j = true ↔ j.val + 1 ∈ l ∧
      valid (i.1.get j) (readRow (table s) j) (readRow (table s) (j.val + 1)).paid = true ∧
      ∀ k : Job i, k.val ∈ l → compatible j k (i.1.get j) (i.1.get k)
        (readRow (table s) j) (readRow (table s) k) = true := by
  rw [step, ite_eq_left ((inRange hx _).2 j.isLt), Bool.and_eq_true, present_iff ht,
    Bool.and_eq_true, dataAt_eq hx j]
  have hp := allF_decode (P := pairTest) (c := delimit s ++ encodeNat j)
    (Q := fun k => pairTest (delimit s ++ encodeNat j) (encodeNat k)) ht (by
      intro b k h
      simp only [pairTest, decode_encodeNat, show decodeNat b = k from Option.some.inj h])
  rw [hp, List.all_eq_true]
  simp only [pairTest, firstFrame_delimit, afterFrame_delimit, decode_encodeNat,
    Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, inRange hx, dataAt_eq hx j]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h k hk
    simpa only [dataAt_eq hx k] using (h k hk).resolve_left (not_not.mpr k.isLt)
  · intro h k hk
    by_cases hlt : k < i.1.length
    · exact Or.inr (by simpa only [dataAt_eq hx (⟨k, hlt⟩ : Job i)] using h ⟨k, hlt⟩ hk)
    · exact Or.inl hlt

private theorem check_iff {s : Bits}
    {l : List ℕ} (ht : bitDecode (tags s) = some l) :
    check s = true ↔ 0 ∈ l ∧ ∀ j ∈ l, step s j = true := by
  rw [check, ht, Option.isSome_some, Bool.true_and, Bool.and_eq_true, present_iff ht,
    allF_decode (Q := step s) ht (fun b k h => by rw [show decodeNat b = k from
      Option.some.inj h]), List.all_eq_true]

private theorem check_end {s : Bits} {i : Input} (hx : bitDecode (firstFrame s) = some i) :
    step s i.1.length = true ↔ (readRow (table s) i.1.length).paid ≤ i.2 := by
  have hk : decodeNat (afterFrame (firstFrame s)) = i.2 := Option.some.inj (decode_pair_fields hx).2
  simp only [step, inRange hx, lt_self_iff_false, ite_false, hk, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt]

private theorem sound {x w : Bits} {i : Input} (hx : bitDecode x = some i)
    (h : verify (x, w) = true) : RobotFlowShopThreeMachinesWeightedLateJobsFeasible i := by
  let s := delimit x ++ w
  have hs : bitDecode (firstFrame s) = some i := by simpa [s] using hx
  have hc : check s = true := (Bool.and_eq_true _ _).mp h |>.2
  obtain ⟨l, ht⟩ := Option.isSome_iff_exists.mp ((Bool.and_eq_true _ _).mp hc).1
  obtain ⟨hz, hall⟩ := (check_iff ht).mp hc
  have cover (m : ℕ) (hm : m ≤ i.1.length) : m ∈ l := by
    induction m with
    | zero => exact hz
    | succ m ih => exact ((step_job hs ht ⟨m, hm⟩).mp (hall m (ih (by omega)))).1
  refine feasible (r := readRow (table s)) ⟨(check_end hs).mp (hall _ (cover _ le_rfl)), ?_⟩
  intro j
  have hj := (step_job hs ht j).mp (hall _ (cover _ j.isLt.le))
  exact ⟨hj.2.1, fun k => hj.2.2 k (cover _ k.isLt.le)⟩

/-! ### Writing a certificate -/

private def fields (r : Row) := [r.a, r.b, r.c, r.e, r.f, r.paid]

private def rows (n : ℕ) (r : ℕ → Row) := List.ofFn fun j : Fin (n + 1) => fields (r j)

private def witness (n : ℕ) (r : ℕ → Row) :=
  delimit (bitEncode (List.range (n + 1))) ++ bitEncode (rows n r)

private theorem read_back {n j : ℕ} (r : ℕ → Row) (hj : j ≤ n) :
    readRow (bitEncode (rows n r)) j = r j := by
  have pick : frameAt (encodeNat j) (bitEncode (rows n r)) = bitEncode (fields (r j)) := by
    change frameAt _ (((rows n r).map bitEncode).map delimit).flatten = _
    simp only [frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat,
      List.getD_eq_getElem?_getD, List.getElem?_map, rows, List.getElem?_ofFn,
      dite_eq_left (Nat.lt_succ_of_le hj), Option.map_some, Option.getD_some]
  have value (k : ℕ) (hk : k < (fields (r j)).length) :
      decodeNat (frameAt (encodeNat k) (bitEncode (fields (r j)))) = (fields (r j))[k] := by
    have h := frameAt_decode (bitDecode_bitEncode (fields (r j)))
      (j := encodeNat k) (by simpa using hk)
    simp only [decode_encodeNat] at h
    exact Option.some.inj h
  simp only [readRow, pick, value 0 (by simp [fields]), value 1 (by simp [fields]),
    value 2 (by simp [fields]), value 3 (by simp [fields]), value 4 (by simp [fields]),
    value 5 (by simp [fields])]
  rfl

private theorem complete {x : Bits} {i : Input} (hx : bitDecode x = some i)
    {r : ℕ → Row} (hr : Spec i r) : verify (x, witness i.1.length r) = true := by
  let s := delimit x ++ witness i.1.length r
  have hs : bitDecode (firstFrame s) = some i := by simpa [s] using hx
  have ht : bitDecode (tags s) = some (List.range (i.1.length + 1)) := by
    simp [tags, s, witness]
  have eq (m : ℕ) (hm : m ≤ i.1.length) : readRow (table s) m = r m := by
    simp only [s, table, witness, afterFrame_delimit, read_back r hm]
  refine (Bool.and_eq_true _ _).mpr ⟨by simp [hx], (check_iff ht).mpr ⟨by simp, ?_⟩⟩
  intro m hm
  have hm' := Nat.le_of_lt_succ (List.mem_range.mp hm)
  rcases hm'.eq_or_lt with he | hlt
  · rw [he, check_end hs, eq _ le_rfl]
    exact hr.1
  · let j : Job i := ⟨m, hlt⟩
    refine (step_job hs ht j).mpr ⟨List.mem_range.mpr (Nat.succ_lt_succ hlt), ?_, ?_⟩
    · rw [eq _ hlt.le, eq _ hlt]
      exact (hr.2 j).1
    · intro k _
      rw [eq _ hlt.le, eq _ k.isLt.le]
      exact (hr.2 j).2 k

/-! ### Polynomial time, including on ill-formed inputs -/

private def Fast (f : Bits → ℕ) := IsPolyTime fun s => encodeNat (f s)

private theorem fastRead {b : Bits → Bits} (hb : IsPolyTime b) : Fast fun s => decodeNat (b s) :=
  polyEncodeAdd hb (polyConst [])

private theorem Fast.plus {f g : Bits → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast fun s => f s + g s := by
  unfold Fast at *
  simpa only [decode_encodeNat] using polyEncodeAdd hf hg

private theorem Fast.lt {f g : Bits → ℕ} (hf : Fast f) (hg : Fast g) :
    IsPolyTime fun s => decide (f s < g s) := by
  unfold Fast at *
  simpa only [decode_encodeNat] using polyNatLt hf hg

private theorem Fast.eq {f g : Bits → ℕ} (hf : Fast f) (hg : Fast g) :
    IsPolyTime fun s => decide (f s = g s) := by
  unfold Fast at *
  simpa only [decode_encodeNat] using polyNatEq hf hg

private theorem fastNum (n : ℕ) : Fast fun _ => n := polyConst (encodeNat n)

private theorem polySeparate {a d b u : Bits → ℕ} (ha : Fast a) (hd : Fast d)
    (hb : Fast b) (hu : Fast u) : IsPolyTime fun s => separate (a s) (d s) (b s) (u s) :=
  combine Bool.or (combine Bool.or (combine Bool.or (hd.eq (fastNum 0)) (hu.eq (fastNum 0)))
    (polyNotB (hb.lt (ha.plus hd)))) (polyNotB (ha.lt (hb.plus hu)))

private theorem fastCell {s : Bits → Bits} {j : Bits → ℕ} (hs : IsPolyTime s) (hj : Fast j)
    (k : ℕ) : Fast fun z => decodeNat (frameAt (encodeNat k)
      (frameAt (encodeNat (j z)) (table (s z)))) :=
  fastRead (polyFrameAt (polyConst _) (polyFrameAt hj
    ((hs.comp polyAfterFrame).comp polyAfterFrame)))

private theorem polyPairTest : IsPolyTime fun z => pairTest (firstFrame z) (afterFrame z) := by
  have s := polyFirstFrame.comp polyFirstFrame
  have j := fastRead (polyFirstFrame.comp polyAfterFrame)
  have k := fastRead polyAfterFrame
  have jobs' := (s.comp polyFirstFrame).comp polyFirstFrame
  have d := polyFrameAt j jobs'
  have g := polyFrameAt k jobs'
  have d₁ := fastRead (d.comp polyFirstFrame)
  have d₂ := fastRead ((d.comp polyAfterFrame).comp polyFirstFrame)
  have g₁ := fastRead (g.comp polyFirstFrame)
  have g₂ := fastRead ((g.comp polyAfterFrame).comp polyFirstFrame)
  have r := fastCell s j
  have t := fastCell s k
  have diff (v : ℕ) := polyNotB ((r v).eq (t v))
  have cross := polySeparate (r 1) d₁ (t 3) g₂
  have same := combine Bool.and (polySeparate (r 1) d₁ (t 1) g₁)
    (polySeparate (r 3) d₂ (t 3) g₂)
  exact combine Bool.or (polyNotB (polyFrameLt k jobs')) (combine Bool.and cross
    (combine Bool.or (j.eq k) (combine Bool.and (diff 0) (combine Bool.and (diff 2)
      (combine Bool.and (diff 4) same)))))

private theorem polyPresent {ts : Bits → Bits} {j : Bits → ℕ} (ht : IsPolyTime ts) (hj : Fast j) :
    IsPolyTime fun s => present (ts s) (j s) :=
  polyAnyF (P := fun a b => decide (decodeNat a = decodeNat b))
    (polyNatEq polyFirstFrame polyAfterFrame) hj ht

private theorem polyStep : IsPolyTime fun z => step (firstFrame z) (decodeNat (afterFrame z)) := by
  have s := polyFirstFrame
  have j := fastRead polyAfterFrame
  have next := j.plus (fastNum 1)
  have jobs' := (s.comp polyFirstFrame).comp polyFirstFrame
  have ts := (s.comp polyAfterFrame).comp polyFirstFrame
  have d := polyFrameAt j jobs'
  have d₁ := fastRead (d.comp polyFirstFrame)
  have d₂ := fastRead ((d.comp polyAfterFrame).comp polyFirstFrame)
  have rest := (d.comp polyAfterFrame).comp polyAfterFrame
  have due := fastRead (rest.comp polyFirstFrame)
  have weight := fastRead (rest.comp polyAfterFrame)
  have r := fastCell s j
  have cost : Fast fun z => charge (dataAt (firstFrame z) (decodeNat (afterFrame z)))
      (readRow (table (firstFrame z)) (decodeNat (afterFrame z))).f := by
    have ht := polyIte (due.lt ((r 4).plus (fastNum 1))) weight (fastNum 0)
    unfold Fast charge
    simp only [decide_eq_true_eq, ← apply_ite encodeNat] at ht
    exact ht
  have paid := ((r 5).plus cost).eq (fastCell s next 5)
  have first := polyNotB ((r 2).lt ((r 1).plus d₁))
  have last := polyNotB ((r 4).lt ((r 3).plus d₂))
  have path := combine Bool.and ((r 0).lt (r 1)) (combine Bool.and first
    (combine Bool.and ((r 2).lt (r 3)) (combine Bool.and last paid)))
  have pairs := polyAllF (P := pairTest) polyPairTest (polyPack s j) ts
  have bound := fastRead ((s.comp polyFirstFrame).comp polyAfterFrame)
  exact polyIteB (polyFrameLt j jobs') (combine Bool.and (polyPresent ts next)
    (combine Bool.and path pairs)) (polyNotB (bound.lt (r 5)))

private theorem polyVerify : IsPolyTime verify := by
  have bits : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp bits
  have s := polyPack x (polyAfterFrame.comp bits)
  have ts := (s.comp polyAfterFrame).comp polyFirstFrame
  have n := polyDecodable_nat
  have hi : PolyDecodable Input := polyDecodable_prod (polyDecodable_list
    (polyDecodable_prod n (polyDecodable_prod n (polyDecodable_prod n n)))) n
  have steps := polyAllF (P := fun c b => step c (decodeNat b)) polyStep s ts
  have test := combine Bool.and (hi _ x) (combine Bool.and ((polyDecodable_list n) _ ts)
    (combine Bool.and (polyPresent ts (fastNum 0)) steps))
  refine polyFromRaw test ?_
  rintro ⟨a, b⟩
  simp only [Function.comp_apply, show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b
    from rfl, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify, check, tags]

/-! ### Bit bounds -/

private theorem input_bounds {x : Bits} {i : Input} (hx : bitDecode x = some i) :
    i.2.size ≤ x.length + 1 ∧ ∀ j : Job i,
      (i.1.get j).1 ≤ 2 ^ (x.length + 1) ∧ (i.1.get j).2.1 ≤ 2 ^ (x.length + 1) := by
  have width {p : Bits} {v : ℕ} (h : bitDecode p = some v) : v.size ≤ p.length + 1 := by
    have hs := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      show decodeNat p = v from Option.some.inj h, BinaryNatEncoding.length_encodeNat] at hs
    exact hs
  obtain ⟨hl, hk⟩ := decode_pair_fields hx
  have frame := length_frames x
  refine ⟨(width hk).trans (by omega), fun j => ?_⟩
  let cost (d : Data) := max d.1.size d.2.1.size - 1
  have hsum := sum_le_of_decode cost (by
    intro p d hd
    have h₁ : d.1.size ≤ (firstFrame p).length + 1 := width (decode_pair_fields hd).1
    have h₂ : d.2.1.size ≤ (firstFrame (afterFrame p)).length + 1 :=
      width (decode_pair_fields (decode_pair_fields hd).2).1
    have := length_frames p
    have := length_frames (afterFrame p)
    unfold cost
    omega) hl
  have hj := (List.le_sum_of_mem (List.mem_map_of_mem (f := cost) (i.1.get_mem j))).trans hsum
  unfold cost at hj
  exact ⟨(Nat.size_le.mp (by omega)).le, (Nat.size_le.mp (by omega)).le⟩

private theorem small_records {x : Bits} {i : Input} (hx : bitDecode x = some i)
    (h : RobotFlowShopThreeMachinesWeightedLateJobsFeasible i) :
    ∃ r, Spec i r ∧ ∀ m, ∀ v ∈ fields (r m), v.size ≤ 2 * x.length + 4 := by
  obtain ⟨hk, hd⟩ := input_bounds hx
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
    (witness n r).length ≤ 2 * ((m + 1) * (2 * (m + 1) + 1)) + 1 +
      (m + 1) * (2 * (6 * (2 * (2 * m + 4) + 1)) + 1) := by
  rw [witness, List.length_append, length_delimit]
  refine Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _) ?_
  · exact bounded_nat_list_encode_length_le _ _ (by simpa using hn)
      (fun j hj => (List.mem_range.mp hj).trans_le (Nat.succ_le_succ hn))
  · change (((rows n r).map bitEncode).map delimit).flatten.length ≤ _
    rw [List.length_flatten]
    refine (List.sum_le_length_nsmul _ (2 * (6 * (2 * (2 * m + 4) + 1)) + 1) ?_).trans ?_
    · simp only [List.forall_mem_map, rows, List.forall_mem_ofFn_iff, length_delimit]
      intro j
      have hb := list_nat_encode_length_le _ _ (hr j)
      simpa [fields] using Nat.add_le_add_right (Nat.mul_le_mul_left 2 hb) 1
    · simp only [List.length_map, rows, List.length_ofFn, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hn)

/-- **ROBOT FLOW SHOP, WEIGHTED NUMBER OF LATE JOBS `F3;R1|p_ij=1;t_ik|Σw_iU_i` belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem robotFlowShopThreeMachinesWeightedLateJobs_mem_NP :
    robotFlowShopThreeMachinesWeightedLateJobsDec ∈ Cslib.Complexity.NP := by
  classical
  open Polynomial in
    refine ⟨C 2 * ((X + 1) * (C 2 * (X + 1) + 1)) + 1 +
      (X + 1) * (C 2 * (C 6 * (C 2 * (C 2 * X + C 4) + 1)) + 1), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [robotFlowShopThreeMachinesWeightedLateJobsDec, hx, verify]
  | some i =>
    simp only [robotFlowShopThreeMachinesWeightedLateJobsDec, hx, decide_eq_true_eq]
    constructor
    · intro h
      obtain ⟨r, hr, hb⟩ := small_records hx h
      exact ⟨witness i.1.length r, by simpa using witness_length (decoded_fst_list_length_le hx) hb,
        complete hx hr⟩
    · rintro ⟨w, -, hw⟩
      exact sound hx hw

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedLateJobs
