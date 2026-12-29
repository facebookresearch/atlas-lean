/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitOpenShopDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.Chain
import Mathlib.Data.List.OfFn
import Mathlib.Order.Interval.Set.Disjoint

/-!
# TWO-PROCESSOR NO-WAIT OPEN-SHOP SCHEDULING belongs to NP

TWO-PROCESSOR NO-WAIT OPEN-SHOP SCHEDULING
(`MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitOpenShop.twoProcessorNoWaitOpenShopDec`)
belongs to `Cslib.Complexity.NP`.

## Implementation notes

A certificate lists one row per job, in the order of the jobs: a tag, then the start and the end
of the job's task on processor `0`, then those on processor `1`. The verifier checks that each
row meets the deadline with the task lengths of its job and runs the two tasks back to back in one
of the two orders; that the tags strictly increase, so that different jobs have different tags;
and that the tasks of any two rows with different tags have different starts on each processor,
the earlier one ending by the start of the other. For two processors the back-to-back condition
already makes the two task intervals of a job disjoint.

The verifier reads the raw bit strings with the loops of
`Cslib.Complexity.PolynomialEncoding.FrameLoop`: `all2` walks the jobs and the rows in lockstep,
`allF` inside `allF` compares every two rows, and `all2` on the rows and the rows shifted by one
frame compares consecutive tags. Sums of task starts and lengths go through
`Cslib.Complexity.PolynomialEncoding.FrameLoop.polyEncodeAdd`, and comparisons through
`polyNatEq` and `polyNatLt`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitOpenShop

open BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.OpenShopScheduling (OpenShopSchedulingInstance)
open MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopScheduling (IsOpenShopSchedule taskLength)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.FramedCNF
open ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### Certificates on decoded data -/

-- A row of a certificate: a tag, then the start and the end of a task on processor `0`, then those
-- of a task on processor `1`.
private abbrev Slots := ℕ × (ℕ × ℕ) × (ℕ × ℕ)

-- The start and the end of the task of a row on processor `p`.
private def slotOn (r : Slots) (p : Fin 2) : ℕ × ℕ := if p = 0 then r.2.1 else r.2.2

-- The start of the task of a row on processor `p`.
private def startOn (r : Slots) (p : Fin 2) : ℕ := (slotOn r p).1

-- The end of the task of a row on processor `p`.
private def endOn (r : Slots) (p : Fin 2) : ℕ := (slotOn r p).2

-- The row `r` of a job with task lengths `job`: each task ends its length after its start and by
-- the deadline `D`, and one of the two tasks starts when the other ends.
private abbrev RowOk (D : ℕ) (job : List ℕ) (r : Slots) : Prop :=
  job.length = 2 ∧ (∀ p : Fin 2, startOn r p + job.getD p 0 = endOn r p ∧ endOn r p ≤ D) ∧
    (endOn r 0 = startOn r 1 ∨ endOn r 1 = startOn r 0)

-- Rows with different tags have different starts on each processor, and the task that starts
-- first ends by the start of the other.
private abbrev KeepApart (r s : Slots) : Prop :=
  r.1 = s.1 ∨ ∀ p : Fin 2, startOn r p ≠ startOn s p ∧
    (startOn s p < startOn r p → endOn s p ≤ startOn r p)

-- The certificate `rows` for the jobs `jobs` and the deadline `D`.
private def Certifies (jobs : List (List ℕ)) (D : ℕ) (rows : List Slots) : Prop :=
  0 < D ∧ List.Forall₂ (RowOk D) jobs rows ∧ rows.Pairwise (fun r s => r.1 < s.1) ∧
    ∀ r ∈ rows, ∀ s ∈ rows, KeepApart r s

-- Two half-open intervals, one ending where the other starts, are disjoint.
private theorem disjoint_of_meet {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d)
    (h : b = c ∨ d = a) : Disjoint (Set.Ico a b) (Set.Ico c d) := by
  rw [Set.Ico_disjoint_Ico]
  omega

-- A certificate yields a feasible schedule: the starts of the rows.
private theorem feasible_of_certifies {jobs : List (List ℕ)} {D : ℕ} {rows : List Slots}
    (h : Certifies jobs D rows) :
    WellFormed (2, jobs, D) ∧ TwoProcessorNoWaitOpenShopFeasible (2, jobs, D) := by
  obtain ⟨hD, hok, htag, hsep⟩ := h
  have hlen : jobs.length = rows.length := hok.length_eq
  let row (j : Fin jobs.length) : Slots := rows[j.1]'(hlen ▸ j.2)
  have hrow (j : Fin jobs.length) : RowOk D (jobs.get j) (row j) := hok.get j.2 (hlen ▸ j.2)
  have hmem (j : Fin jobs.length) : row j ∈ rows := List.getElem_mem _
  -- different jobs have rows with different tags
  have hne {j k : Fin jobs.length} (hjk : j ≠ k) : (row j).1 ≠ (row k).1 := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hlt
    · exact (List.pairwise_iff_getElem.mp htag _ _ _ _ hlt).ne
    · exact (List.pairwise_iff_getElem.mp htag _ _ _ _ hlt).ne'
  have hapart {j k : Fin jobs.length} (hjk : j ≠ k) (p : Fin 2) :
      startOn (row j) p ≠ startOn (row k) p ∧
        (startOn (row k) p < startOn (row j) p → endOn (row k) p ≤ startOn (row j) p) :=
    ((hsep _ (hmem j) _ (hmem k)).resolve_left (hne hjk)) p
  have hlenTask (p : Fin 2) (j : Fin jobs.length) :
      startOn (row j) p + taskLength (2, jobs, D) p j = endOn (row j) p :=
    ((hrow j).2.1 p).1
  refine ⟨⟨⟨Nat.two_pos, fun job hj => ?_, hD⟩, rfl⟩, fun p j => startOn (row j) p,
    ⟨fun p j k hjk => ?_, fun p j k hkj => ?_, fun j p q hpq => ?_, fun p j => ?_⟩, fun j => ?_⟩
  · obtain ⟨j, rfl⟩ := List.get_of_mem hj
    exact (hrow j).1
  · by_contra hne'
    exact (hapart hne' p).1 hjk
  · have hjk : j ≠ k := by
      rintro rfl
      exact lt_irrefl _ hkj
    rw [hlenTask p k]
    exact (hapart hjk p).2 hkj
  · have hd := disjoint_of_meet (Nat.le.intro (hlenTask 0 j)) (Nat.le.intro (hlenTask 1 j))
      (hrow j).2.2
    simp only
    rw [hlenTask p j, hlenTask q j]
    fin_cases p <;> fin_cases q
    · exact absurd rfl hpq
    · exact hd
    · exact hd.symm
    · exact absurd rfl hpq
  · simp only
    rw [hlenTask p j]
    exact ((hrow j).2.1 p).2
  · rcases (hrow j).2.2 with h | h
    · exact ⟨0, 1, by simp, by rw [hlenTask 0 j, h]⟩
    · exact ⟨1, 0, by simp, by rw [hlenTask 1 j, h]⟩

-- The row of job `j` for a schedule `σ`: the index of the job as its tag, and the start and the
-- end of each of its tasks.
private def rowOf {jobs : List (List ℕ)} (D : ℕ) (σ : Fin 2 → Fin jobs.length → ℕ)
    (j : Fin jobs.length) : Slots :=
  (j, (σ 0 j, σ 0 j + taskLength (2, jobs, D) 0 j), (σ 1 j, σ 1 j + taskLength (2, jobs, D) 1 j))

private theorem startOn_rowOf {jobs : List (List ℕ)} (D : ℕ) (σ : Fin 2 → Fin jobs.length → ℕ)
    (j : Fin jobs.length) (p : Fin 2) : startOn (rowOf D σ j) p = σ p j := by
  fin_cases p <;> rfl

private theorem endOn_rowOf {jobs : List (List ℕ)} (D : ℕ) (σ : Fin 2 → Fin jobs.length → ℕ)
    (j : Fin jobs.length) (p : Fin 2) :
    endOn (rowOf D σ j) p = σ p j + taskLength (2, jobs, D) p j := by
  fin_cases p <;> rfl

-- A feasible schedule yields a certificate: its rows.
private theorem certifies_of_feasible {jobs : List (List ℕ)} {D : ℕ}
    {σ : Fin 2 → Fin jobs.length → ℕ} (hw : WellFormed (2, jobs, D))
    (hs : IsOpenShopSchedule (2, jobs, D) σ)
    (hnw : ∀ j, ∃ p q : Fin 2, p ≠ q ∧ σ q j = σ p j + taskLength (2, jobs, D) p j) :
    Certifies jobs D (List.ofFn (rowOf D σ)) := by
  refine ⟨hw.1.2.2, List.forall₂_iff_get.mpr ⟨by simp, fun i hi hi' => ?_⟩,
    List.pairwise_ofFn.mpr fun _ _ h => h, fun r hr s hs' => ?_⟩
  · rw [List.get_ofFn]
    set j : Fin jobs.length := ⟨i, hi⟩
    have hj : Fin.cast (List.length_ofFn (f := rowOf D σ)) ⟨i, hi'⟩ = j := rfl
    rw [hj]
    refine ⟨hw.1.2.1 _ (List.get_mem _ _), fun p => ⟨?_, ?_⟩, ?_⟩
    · rw [startOn_rowOf, endOn_rowOf]
      rfl
    · rw [endOn_rowOf]
      exact hs.2.2.2 p j
    · obtain ⟨p, q, hpq, h⟩ := hnw j
      simp only [startOn_rowOf, endOn_rowOf]
      fin_cases p <;> fin_cases q
      · exact absurd rfl hpq
      · exact Or.inl h.symm
      · exact Or.inr h.symm
      · exact absurd rfl hpq
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hs'
    by_cases hjk : j = k
    · exact Or.inl (by rw [hjk])
    · refine Or.inr fun p => ?_
      rw [startOn_rowOf, startOn_rowOf, endOn_rowOf]
      exact ⟨fun h => hjk (hs.1 p h), hs.2.1 p j k⟩

/-! ### The check on raw bit strings -/

-- The raw start and end `δ(s) e` of the task on processor `p` of a raw row
-- `δ(t) δ(δ(s₀) e₀) δ(s₁) e₁`, where `δ` frames a payload.
private def slotRaw (r : List Bool) (p : Fin 2) : List Bool :=
  if p = 0 then firstFrame (afterFrame r) else afterFrame (afterFrame r)

-- The raw start of the task on processor `p` of a raw row.
private def rawStart (r : List Bool) (p : Fin 2) : List Bool := firstFrame (slotRaw r p)

-- The raw end of the task on processor `p` of a raw row.
private def rawEnd (r : List Bool) (p : Fin 2) : List Bool := afterFrame (slotRaw r p)

-- The raw length of the task on processor `p` of a raw job `δ(l₀) δ(l₁)`.
private def rawLength (job : List Bool) (p : Fin 2) : List Bool :=
  if p = 0 then firstFrame job else firstFrame (afterFrame job)

-- The task of the raw row `r` on processor `p` ends the raw length of the raw job `job` after its
-- start, and by the raw deadline `D`.
private def onTime (D job r : List Bool) (p : Fin 2) : Bool :=
  decide (decodeNat (encodeNat (decodeNat (rawStart r p) + decodeNat (rawLength job p))) =
      decodeNat (rawEnd r p)) && !decide (decodeNat D < decodeNat (rawEnd r p))

-- `RowOk` on raw bit strings.
private def rowOkRaw (D job r : List Bool) : Bool :=
  frameCountEq (encodeNat 2) job && onTime D job r 0 && onTime D job r 1 &&
    (decide (decodeNat (rawEnd r 0) = decodeNat (rawStart r 1)) ||
      decide (decodeNat (rawEnd r 1) = decodeNat (rawStart r 0)))

-- On processor `p`, the raw rows `r` and `s` have different starts, and the task of `s` ends by
-- the start of the task of `r` if it starts first.
private def apartOn (r s : List Bool) (p : Fin 2) : Bool :=
  !decide (decodeNat (rawStart r p) = decodeNat (rawStart s p)) &&
    (!decide (decodeNat (rawStart s p) < decodeNat (rawStart r p)) ||
      !decide (decodeNat (rawStart r p) < decodeNat (rawEnd s p)))

-- `KeepApart` on raw bit strings.
private def keepApartRaw (r s : List Bool) : Bool :=
  decide (decodeNat (firstFrame r) = decodeNat (firstFrame s)) || (apartOn r s 0 && apartOn r s 1)

-- The raw row `s` has a larger tag than the raw row `r`, or is empty.
private def tagStep (_ r s : List Bool) : Bool :=
  s.isEmpty || decide (decodeNat (firstFrame r) < decodeNat (firstFrame s))

-- The tags of the raw rows `w` strictly increase: each row is compared with the next one, and the
-- last row with an empty frame.
private def tagsRaw (w : List Bool) : Bool :=
  w.isEmpty || all2 tagStep [] w (afterFrame w ++ delimit [])

-- The check on a raw instance `δ(m) δ(jobs) D` and a raw certificate `w`.
private def checkRaw (x w : List Bool) : Bool :=
  decide (decodeNat (firstFrame x) = decodeNat (encodeNat 2)) &&
    decide (decodeNat [] < decodeNat (afterFrame (afterFrame x))) &&
    all2 rowOkRaw (afterFrame (afterFrame x)) (firstFrame (afterFrame x)) w && tagsRaw w &&
    allF (fun ws r => allF keepApartRaw r ws) w w

/-! ### The raw check reads the decoded instance and certificate -/

-- The fields of a raw row that decodes to `r`.
private theorem raw_fields {b : List Bool} {r : Slots} (h : bitDecode b = some r) :
    decodeNat (firstFrame b) = r.1 ∧ (∀ p, decodeNat (rawStart b p) = startOn r p) ∧
      ∀ p, decodeNat (rawEnd b p) = endOn r p := by
  obtain ⟨t, u, v⟩ := r
  obtain ⟨ht, huv⟩ := decode_pair_fields h
  obtain ⟨hu, hv⟩ := decode_pair_fields huv
  -- the raw slot on each processor decodes to the slot of the row
  have hslot (p : Fin 2) : bitDecode (slotRaw b p) = some (slotOn (t, u, v) p) := by
    fin_cases p
    · exact hu
    · exact hv
  exact ⟨Option.some.inj ht, fun p => Option.some.inj (decode_pair_fields (hslot p)).1,
    fun p => Option.some.inj (decode_pair_fields (hslot p)).2⟩

-- The lengths of a raw job that decodes to a list of two lengths.
private theorem raw_lengths {b : List Bool} {job : List ℕ} (h : bitDecode b = some job)
    (hl : job.length = 2) (p : Fin 2) : decodeNat (rawLength b p) = job.getD p 0 := by
  rw [decode_list_nat] at h
  obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨c, d, rfl⟩ := List.length_eq_two.mp (by simpa using hl)
  rw [blocks_decode_sound hbs]
  fin_cases p
  · simp [rawLength]
  · simpa [rawLength, Function.comp_def] using congrArg decodeNat (firstFrame_delimit d [])

private theorem rowOkRaw_eq {D job r : List Bool} {js : List ℕ} {row : Slots}
    (hj : bitDecode job = some js) (hr : bitDecode r = some row) :
    rowOkRaw D job r = decide (RowOk (decodeNat D) js row) := by
  obtain ⟨-, hs, he⟩ := raw_fields hr
  rw [Bool.eq_iff_iff, decide_eq_true_iff, rowOkRaw, frameCountEq_decode hj, decode_encodeNat]
  by_cases hl : js.length = 2
  · simp only [onTime, RowOk, hl, Fin.forall_fin_two, hs, he, raw_lengths hj hl, decode_encodeNat,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, not_lt, true_and, and_assoc]
  · simp [RowOk, hl]

private theorem keepApartRaw_eq {r s : List Bool} {a b : Slots} (hr : bitDecode r = some a)
    (hs : bitDecode s = some b) : keepApartRaw r s = decide (KeepApart a b) := by
  obtain ⟨ta, sa, -⟩ := raw_fields hr
  obtain ⟨tb, sb, eb⟩ := raw_fields hs
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [keepApartRaw, apartOn, KeepApart, Fin.forall_fin_two, ta, tb, sa, sb, eb,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, imp_iff_not_or, not_lt, ne_eq]

-- For a test `g` that accepts every pair ending in `z` and agrees with `R` on the other pairs,
-- testing `g` on consecutive entries of `a :: l`, and on its last entry followed by `z`, decides
-- whether `a :: l` is a chain for `R`, when `z` is not in `l`.
private theorem all_zip_shift {α : Type} (R : α → α → Prop) [DecidableRel R] (g : α → α → Bool)
    (z : α) (hz : ∀ a, g a z = true) (hg : ∀ a b, b ≠ z → g a b = decide (R a b)) :
    ∀ (a : α) (l : List α), z ∉ l →
      (((a :: l).zip (l ++ [z])).all fun q => g q.1 q.2) = decide ((a :: l).IsChain R)
  | a, [], _ => by simp [hz]
  | a, b :: l, hl => by
    have hb : b ≠ z := fun h => hl (h ▸ List.mem_cons_self ..)
    rw [List.cons_append, List.zip_cons_cons, List.all_cons,
      all_zip_shift R g z hz hg b l fun h => hl (List.mem_cons_of_mem _ h), hg a b hb]
    simp only [List.isChain_cons_cons, Bool.decide_and]

private theorem tagsRaw_eq {w : List Bool} {rows : List Slots} (hw : bitDecode w = some rows) :
    tagsRaw w = decide (rows.Pairwise fun r s => r.1 < s.1) := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some rows at hw
  obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.mp hw
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  -- the tags of the raw rows are those of the rows, and no raw row is empty
  have key : bs.map (fun b => decodeNat (firstFrame b)) = rows.map Prod.fst ∧ [] ∉ bs := by
    clear hbs hm hw
    induction hf with
    | nil => simp
    | cons h _ ih =>
      refine ⟨by simp [ih.1, (raw_fields h).1], ?_⟩
      simp only [List.mem_cons, not_or]
      refine ⟨fun he => ?_, ih.2⟩
      subst he
      exact Option.some_ne_none _ h.symm
  have hpw : rows.Pairwise (fun r s => r.1 < s.1) ↔
      (rows.map Prod.fst).IsChain (· < ·) := by
    rw [List.isChain_iff_pairwise, List.pairwise_map]
  rw [blocks_decode_sound hbs, Bool.eq_iff_iff, decide_eq_true_iff, hpw, ← key.1,
    List.isChain_map]
  cases bs with
  | nil => simp [tagsRaw]
  | cons b bs =>
    have hy : afterFrame ((b :: bs).map delimit).flatten ++ delimit [] =
        ((bs ++ [[]]).map delimit).flatten := by
      simp
    have hz : [] ∉ bs := fun h => key.2 (List.mem_cons_of_mem _ h)
    have he : ((b :: bs).map delimit).flatten.isEmpty = false := by
      have hl := length_delimit b
      cases hd : delimit b with
      | nil => simp [hd] at hl
      | cons _ _ => simp [hd]
    rw [tagsRaw, he, Bool.false_or, hy, all2_frames, all_zip_shift
      (fun b c => decodeNat (firstFrame b) < decodeNat (firstFrame c)) (tagStep []) []
      (fun _ => by simp [tagStep]) (fun a c hc => by simp [tagStep, hc]) b bs hz]
    simp

-- On a raw instance and a raw certificate that decode, the raw check holds exactly when the
-- instance has two processors and the certificate certifies it.
private theorem checkRaw_iff {x w : List Bool} {m D : ℕ} {jobs : List (List ℕ)}
    {rows : List Slots} (hx : bitDecode x = some (m, jobs, D)) (hw : bitDecode w = some rows) :
    checkRaw x w = true ↔ m = 2 ∧ Certifies jobs D rows := by
  obtain ⟨hm, hx'⟩ := decode_pair_fields hx
  obtain ⟨hJ, hD⟩ := decode_pair_fields hx'
  have em : decodeNat (firstFrame x) = m := Option.some.inj hm
  have eD : decodeNat (afterFrame (afterFrame x)) = D := Option.some.inj hD
  have hrows := all2_decode (P := rowOkRaw) (Q := fun js row => decide (RowOk D js row))
    (c := afterFrame (afterFrame x)) hJ hw fun b c js row hb hc => by rw [rowOkRaw_eq hb hc, eD]
  have hpairs := allF_decode (P := fun ws r => allF keepApartRaw r ws)
    (Q := fun a => rows.all fun b => decide (KeepApart a b)) (c := w) hw
    fun b a hb => allF_decode hw fun c b' hc => keepApartRaw_eq hb hc
  rw [checkRaw, hrows, hpairs, tagsRaw_eq hw, em, eD, decode_encodeNat,
    show decodeNat ([] : List Bool) = 0 from rfl]
  simp only [Certifies, List.forall₂_iff_zip, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Prod.forall, and_assoc]

/-! ### The verifier is polynomial-time -/

private theorem polySlotRaw {r : List Bool → List Bool} (hr : IsPolyTime r) (p : Fin 2) :
    IsPolyTime fun s => slotRaw (r s) p := by
  fin_cases p
  · simpa [slotRaw, Function.comp_def] using (hr.comp polyAfterFrame).comp polyFirstFrame
  · simpa [slotRaw, Function.comp_def] using (hr.comp polyAfterFrame).comp polyAfterFrame

private theorem polyRawStart {r : List Bool → List Bool} (hr : IsPolyTime r) (p : Fin 2) :
    IsPolyTime fun s => rawStart (r s) p :=
  (polySlotRaw hr p).comp polyFirstFrame

private theorem polyRawEnd {r : List Bool → List Bool} (hr : IsPolyTime r) (p : Fin 2) :
    IsPolyTime fun s => rawEnd (r s) p :=
  (polySlotRaw hr p).comp polyAfterFrame

private theorem polyRawLength {j : List Bool → List Bool} (hj : IsPolyTime j) (p : Fin 2) :
    IsPolyTime fun s => rawLength (j s) p := by
  fin_cases p
  · simpa [rawLength, Function.comp_def] using hj.comp polyFirstFrame
  · simpa [rawLength, Function.comp_def] using (hj.comp polyAfterFrame).comp polyFirstFrame

private theorem polyRowOk : IsPolyTime fun s =>
    rowOkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hD := polyFirstFrame
  have hj := polyAfterFrame.comp polyFirstFrame
  have hr := polyAfterFrame.comp polyAfterFrame
  have ht (p : Fin 2) : IsPolyTime fun s =>
      onTime (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) p :=
    combine Bool.and (polyNatEq (polyEncodeAdd (polyRawStart hr p) (polyRawLength hj p))
      (polyRawEnd hr p)) (polyNotB (polyNatLt hD (polyRawEnd hr p)))
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (polyFrameCountEq (polyConst (encodeNat 2)) hj) (ht 0)) (ht 1))
    (combine Bool.or (polyNatEq (polyRawEnd hr 0) (polyRawStart hr 1))
      (polyNatEq (polyRawEnd hr 1) (polyRawStart hr 0)))

private theorem polyKeepApart : IsPolyTime fun s => keepApartRaw (firstFrame s) (afterFrame s) := by
  have hr := polyFirstFrame
  have hs := polyAfterFrame
  have ha (p : Fin 2) : IsPolyTime fun x => apartOn (firstFrame x) (afterFrame x) p :=
    combine Bool.and (polyNotB (polyNatEq (polyRawStart hr p) (polyRawStart hs p)))
      (combine Bool.or (polyNotB (polyNatLt (polyRawStart hs p) (polyRawStart hr p)))
        (polyNotB (polyNatLt (polyRawStart hr p) (polyRawEnd hs p))))
  exact combine Bool.or (polyNatEq (hr.comp polyFirstFrame) (hs.comp polyFirstFrame))
    (combine Bool.and (ha 0) (ha 1))

private theorem polyTags {W : List Bool → List Bool} (hW : IsPolyTime W) :
    IsPolyTime fun s => tagsRaw (W s) := by
  have hstep : IsPolyTime fun s =>
      tagStep (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.or ((polyAfterFrame.comp polyAfterFrame).comp polyIsEmpty)
      (polyNatLt ((polyAfterFrame.comp polyFirstFrame).comp polyFirstFrame)
        ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame))
  exact combine Bool.or (hW.comp polyIsEmpty) (polyAll2 hstep (polyConst []) hW
    (StreamScan.polyAppend (hW.comp polyAfterFrame) (polyConst (delimit []))))

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hD := (hX.comp polyAfterFrame).comp polyAfterFrame
  have hJ := (hX.comp polyAfterFrame).comp polyFirstFrame
  have hpairs := polyAllF (P := fun ws r => allF keepApartRaw r ws)
    (polyAllF polyKeepApart polyAfterFrame polyFirstFrame) hW hW
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyNatEq (hX.comp polyFirstFrame) (polyConst (encodeNat 2)))
    (polyNatLt (polyConst []) hD)) (polyAll2 polyRowOk hD hJ hW)) (polyTags hW)) hpairs

-- The verifier on a raw instance `x` and a raw certificate `w`: the raw check holds, and both
-- decode.
private def verify : List Bool × List Bool → Bool
  | (x, w) => checkRaw x w && ((bitDecode (α := OpenShopSchedulingInstance) x).isSome &&
      (bitDecode (α := List Slots) w).isSome)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hn := polyDecodable_nat
  have hinst : PolyDecodable OpenShopSchedulingInstance :=
    polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list (polyDecodable_list hn)) hn)
  have hslot := polyDecodable_prod hn hn
  have hcert : PolyDecodable (List Slots) :=
    polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hslot hslot))
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  refine polyFromRaw (combine Bool.and (polyCheckRaw hX hW)
    (combine Bool.and (hinst _ hX) (hcert _ hW))) fun q => ?_
  obtain ⟨x, w⟩ := q
  simp only [Function.comp_apply,
    show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl, firstFrame_delimit,
    afterFrame_delimit, StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

-- The canonical encoding of a list frames the encoding of each entry.
private theorem length_bitEncode_list {α : Type} [BitstringEncoding α] (l : List α) :
    (bitEncode l).length = (l.map fun a => 2 * (bitEncode a).length + 1).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (delimit (bitEncode a) ++ bitEncode l).length = _
    rw [List.length_append, length_delimit, ih, List.map_cons, List.sum_cons]

-- The canonical encoding of a row.
private theorem length_bitEncode_slots (r : Slots) :
    (bitEncode r).length =
      2 * r.1.size + 2 * (bitEncode r.2.1).length + (bitEncode r.2.2).length + 2 := by
  obtain ⟨t, a, b⟩ := r
  change (delimit (bitEncode t) ++ (delimit (bitEncode a) ++ bitEncode b)).length = _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  omega

-- On a bit string `x` that decodes to an instance with two processors, the certificate of a
-- schedule whose tasks all end by the deadline has at most `|x| (22 |x| + 29)` bits.
private theorem length_certificate_le {x : List Bool} {jobs : List (List ℕ)} {D : ℕ}
    (hx : bitDecode x = some (2, jobs, D)) (σ : Fin 2 → Fin jobs.length → ℕ)
    (hσ : ∀ p j, σ p j + taskLength (2, jobs, D) p j ≤ D) :
    (bitEncode (List.ofFn (rowOf D σ))).length ≤ x.length * (22 * x.length + 29) := by
  have hn : jobs.length ≤ x.length := decoded_middle_list_length_le hx
  have hD : D.size ≤ x.length + 1 := by
    have eD : decodeNat (afterFrame (afterFrame x)) = D :=
      Option.some.inj (decode_pair_fields (decode_pair_fields hx).2).2
    have h₁ := length_normalizeNat_le (afterFrame (afterFrame x))
    have h₂ := length_afterFrame_le (afterFrame x)
    have h₃ := length_afterFrame_le x
    rw [normalizeNat_eq_encode_decode, eD, BinaryNatEncoding.length_encodeNat] at h₁
    omega
  have hrow (j : Fin jobs.length) :
      2 * (bitEncode (rowOf D σ j)).length + 1 ≤ 22 * x.length + 29 := by
    have ht : (j : ℕ).size ≤ x.length :=
      Nat.size_le.mpr (lt_of_lt_of_le (j.isLt.trans_le hn) Nat.lt_two_pow_self.le)
    have hs (p : Fin 2) : (σ p j).size ≤ x.length + 1 :=
      (Nat.size_le_size (le_trans (Nat.le_add_right _ _) (hσ p j))).trans hD
    have he (p : Fin 2) : (σ p j + taskLength (2, jobs, D) p j).size ≤ x.length + 1 :=
      (Nat.size_le_size (hσ p j)).trans hD
    rw [length_bitEncode_slots, BinaryNatEncoding.bitEncode_pair_nat_length,
      BinaryNatEncoding.bitEncode_pair_nat_length]
    have := hs 0
    have := hs 1
    have := he 0
    have := he 1
    simp only [rowOf]
    omega
  rw [length_bitEncode_list, List.map_ofFn]
  have hsum := List.sum_le_length_nsmul (List.ofFn ((fun a => 2 * (bitEncode a).length + 1) ∘
    rowOf D σ)) (22 * x.length + 29) fun c hc => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
      exact hrow j
  rw [List.length_ofFn, smul_eq_mul] at hsum
  exact hsum.trans (Nat.mul_le_mul_right _ hn)

/-- **TWO-PROCESSOR NO-WAIT OPEN-SHOP SCHEDULING belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorNoWaitOpenShop_mem_NP :
    twoProcessorNoWaitOpenShopDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 22 * Polynomial.X + Polynomial.C 29), verify, polyVerify,
    fun x => ?_⟩
  cases hx : bitDecode (α := OpenShopSchedulingInstance) x with
  | none => simp [twoProcessorNoWaitOpenShopDec, verify, hx]
  | some i =>
    obtain ⟨m, jobs, D⟩ := i
    simp only [twoProcessorNoWaitOpenShopDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, hs, hnw⟩
      obtain rfl : m = 2 := hw.2
      refine ⟨bitEncode (List.ofFn (rowOf D σ)), by simpa using length_certificate_le hx σ hs.2.2.2,
        ?_⟩
      simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.and_true]
      exact (checkRaw_iff hx (bitDecode_bitEncode _)).mpr ⟨rfl, certifies_of_feasible hw hs hnw⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Slots) w with
      | none => simp [verify, hw] at hv
      | some rows =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.and_true] at hv
        obtain ⟨rfl, hc⟩ := (checkRaw_iff hx hw).mp hv
        exact feasible_of_certifies hc

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitOpenShop
