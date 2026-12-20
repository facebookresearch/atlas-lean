/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop

/-!
# MPT open shop with a makespan bound belongs to NP

A certificate supplies a table of binary start and finish times and a list of indices.
Checking that the list contains both dimensions and is closed under predecessors lets
`eachIndex` quantify over the indices of either input list. Only listed processors are
compared, and the verifier never loops up to the processor count or the time bound.

The time table merely supplies two numbers per lookup. Even on a malformed table the
lookups are total, and the verifier checks their values for every task and every pair of
conflicting tasks. For completeness a rectangular table and all indices up to the input
length suffice.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopMakespan

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open MultipurposeFlowShopThreeJobs (MultipurposeFlowShopThreeJobsInstance Job Stage processingTime)
open MultiprocessorTaskOpenShopPrecedenceMakespan (IsMPTOpenShopSchedule)
open MultiprocessorTaskOpenShopThreeMachines (MultiprocessorTaskOpenShopThreeMachinesFeasible)

private abbrev B := List Bool
private abbrev Input := MultipurposeFlowShopThreeJobsInstance
private abbrev pack (a b : B) := delimit a ++ b

/-! ### Loops over job and stage indices -/

private def stages (d : B) := firstFrame (afterFrame (firstFrame d))
private def jobs (d : B) := firstFrame (afterFrame (afterFrame (firstFrame d)))
private def bound (d : B) := afterFrame (afterFrame (afterFrame (firstFrame d)))
private def pool (d : B) := firstFrame (afterFrame d)
private def table (d : B) := afterFrame (afterFrame d)

private def containsCount (xs l : B) := anyF (fun a k => frameCountEq k a) xs l

private def closed (l : B) :=
  allF (fun a j => decide (decodeNat j = decodeNat []) ||
    anyF (fun n k => decide (decodeNat k + decodeNat [true] = decodeNat n)) j a) l l

private def indicesOk (d : B) :=
  (bitDecode (α := List ℕ) (pool d)).isSome && closed (pool d) &&
    containsCount (stages d) (pool d) && containsCount (jobs d) (pool d)

private def eachIndex (P : B → B → Bool) (c l xs : B) :=
  allF (fun z j => !frameLt j (firstFrame z) || P (afterFrame z) (normalizeNat j)) (pack xs c) l

private def tasks (P : B → B → Bool) (c d : B) :=
  eachIndex (fun z j => eachIndex (fun y s => P (afterFrame y) (pack (firstFrame y) s))
    (pack j (firstFrame z)) (pool (afterFrame z)) (stages (afterFrame z)))
    (pack c d) (pool d) (jobs d)

private def key {n r : ℕ} (j : Fin n) (s : Fin r) := pack (encodeNat j.val) (encodeNat s.val)

private theorem containsCount_iff {xs l : B} {rows : List (List ℕ)} {L : List ℕ}
    (hx : bitDecode xs = some rows) (hl : bitDecode l = some L) :
    containsCount xs l = true ↔ rows.length ∈ L := by
  rw [containsCount, anyF_decode (Q := fun n => decide (rows.length = n)) hl (by
    intro b n hn
    rw [frameCountEq_decode hx, show decodeNat b = n from Option.some.inj hn])]
  simp

private theorem closed_iff {l : B} {L : List ℕ} (hl : bitDecode l = some L) :
    closed l = true ↔ ∀ n ∈ L, n = 0 ∨ ∃ k ∈ L, k + 1 = n := by
  unfold closed
  rw [allF_decode (Q := fun n => decide (n = 0) || L.any fun k => decide (k + 1 = n)) hl (by
    intro b n hn
    rw [anyF_decode (Q := fun k => decide (k + 1 = n)) hl (by
      intro u k hk
      rw [show decodeNat u = k from Option.some.inj hk,
        show decodeNat b = n from Option.some.inj hn]
      rfl), show decodeNat b = n from Option.some.inj hn]
    rfl)]
  simp

private structure Fields (d : B) (i : Input) : Prop where
  machines : decodeNat (firstFrame (firstFrame d)) = i.1
  sets : bitDecode (stages d) = some i.2.1
  rows : bitDecode (jobs d) = some i.2.2.1
  deadline : decodeNat (bound d) = i.2.2.2

private theorem fields_of_decode {d : B} {i : Input} (h : bitDecode (firstFrame d) = some i) :
    Fields d i := by
  obtain ⟨hm, h₁⟩ := decode_pair_fields h
  obtain ⟨hs, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hj, hk⟩ := decode_pair_fields h₂
  exact ⟨Option.some.inj hm, hs, hj, Option.some.inj hk⟩

private def Covers (l : B) (n : ℕ) :=
  ∃ L : List ℕ, bitDecode l = some L ∧ ∀ k < n, k ∈ L

private theorem covers_both {d : B} {i : Input} (hf : Fields d i) (h : indicesOk d = true) :
    Covers (pool d) i.2.1.length ∧ Covers (pool d) i.2.2.1.length := by
  simp only [indicesOk, Bool.and_eq_true, Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨⟨L, hl⟩, hc⟩, hs⟩, hj⟩ := h
  have down : ∀ n ∈ L, Covers (pool d) n := by
    intro n hn
    refine ⟨L, hl, fun k hk => ?_⟩
    induction n with
    | zero => omega
    | succ m ih =>
      obtain hm | ⟨p, hp, he⟩ := (closed_iff hl).mp hc _ hn
      · omega
      have hm : m ∈ L := (show p = m by omega) ▸ hp
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
      · exact hm
      · exact ih hm hlt
  exact ⟨down _ ((containsCount_iff hf.sets hl).mp hs),
    down _ ((containsCount_iff hf.rows hl).mp hj)⟩

private theorem eachIndex_iff {xs l : B} {rows : List (List ℕ)}
    (hx : bitDecode xs = some rows) (hc : Covers l rows.length) (P : B → B → Bool) (c : B) :
    eachIndex P c l xs = true ↔ ∀ j : Fin rows.length, P c (encodeNat j.val) = true := by
  obtain ⟨L, hl, hall⟩ := hc
  unfold eachIndex
  rw [allF_decode (Q := fun j => !decide (j < rows.length) || P c (encodeNat j)) hl (by
    intro b n hn
    rw [pack, firstFrame_delimit, afterFrame_delimit, frameLt_decode hx,
      normalizeNat_eq_encode_decode, show decodeNat b = n from Option.some.inj hn])]
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · intro h j
    exact (h j (hall j j.isLt)).resolve_left (not_not.mpr j.isLt)
  · intro h n _
    exact or_iff_not_imp_left.mpr fun hn => h ⟨n, not_not.mp hn⟩

private theorem tasks_iff {d : B} {i : Input} (hf : Fields d i) (hi : indicesOk d = true)
    (P : B → B → Bool) (c : B) :
    tasks P c d = true ↔ ∀ j : Job i, ∀ s : Stage i, P c (key j s) = true := by
  obtain ⟨hs, hj⟩ := covers_both hf hi
  simp only [tasks, eachIndex_iff hf.rows hj, pack, firstFrame_delimit, afterFrame_delimit,
    eachIndex_iff hf.sets hs, key]

/-! ### Well-formedness on raw fields -/

private def member (xs k : B) := anyF (fun a b => decide (decodeNat a = decodeNat b)) k xs
private def included (xs ys : B) := allF member ys xs
private def overlap (xs ys : B) := anyF member ys xs

private theorem member_eq {xs : B} {X : List ℕ} (hx : bitDecode xs = some X) (k : B) :
    member xs k = decide (decodeNat k ∈ X) := by
  rw [member, anyF_decode (Q := fun n => decide (decodeNat k = n)) hx (by
    intro b n hn
    rw [show decodeNat b = n from Option.some.inj hn])]
  rw [Bool.eq_iff_iff]
  simp

private theorem included_iff {xs ys : B} {X Y : List ℕ} (hx : bitDecode xs = some X)
    (hy : bitDecode ys = some Y) : included xs ys = true ↔ X.toFinset ⊆ Y.toFinset := by
  rw [included, allF_decode (Q := fun n => decide (n ∈ Y)) hx (by
    intro b n hn
    rw [member_eq hy, show decodeNat b = n from Option.some.inj hn])]
  simp only [List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h _ hk => List.mem_toFinset.mpr (h _ (List.mem_toFinset.mp hk)),
    fun h _ hk => List.mem_toFinset.mp (h (List.mem_toFinset.mpr hk))⟩

private theorem overlap_iff {xs ys : B} {X Y : List ℕ} (hx : bitDecode xs = some X)
    (hy : bitDecode ys = some Y) : overlap xs ys = true ↔ ∃ k, k ∈ X ∧ k ∈ Y := by
  rw [overlap, anyF_decode (Q := fun n => decide (n ∈ Y)) hx (by
    intro b n hn
    rw [member_eq hy, show decodeNat b = n from Option.some.inj hn])]
  simp

private def distinct (d : B) :=
  eachIndex (fun z a => eachIndex (fun y b =>
    let A := frameAt (firstFrame y) (afterFrame y)
    let B' := frameAt b (afterFrame y)
    decide (decodeNat (firstFrame y) = decodeNat b) || !(included A B' && included B' A))
    (pack a (stages z)) (pool z) (stages z)) d (pool d) (stages d)

private theorem readFrame {α : Type} [BitstringEncoding α] {xs : B} {X : List α}
    (hx : bitDecode xs = some X) (j : Fin X.length) :
    bitDecode (frameAt (encodeNat j.val) xs) = some (X.get j) := by
  have h := frameAt_decode hx (j := encodeNat j.val) (by simp)
  simpa only [decode_encodeNat, List.get_eq_getElem] using h

private theorem distinct_iff {d : B} {i : Input} (hf : Fields d i) (hi : indicesOk d = true) :
    distinct d = true ↔ (i.2.1.map List.toFinset).Nodup := by
  have hs := (covers_both hf hi).1
  simp only [distinct, eachIndex_iff hf.sets hs, pack, firstFrame_delimit, afterFrame_delimit,
    decode_encodeNat, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    ← Bool.not_eq_true, Bool.and_eq_true, included_iff (readFrame hf.sets _) (readFrame hf.sets _),
    ← Finset.Subset.antisymm_iff, List.get_eq_getElem]
  constructor
  · intro h
    apply List.nodup_iff_injective_getElem.mpr
    intro a b he
    simp only [List.getElem_map] at he
    exact Fin.ext ((h ⟨a, by simpa using a.isLt⟩ ⟨b, by simpa using b.isLt⟩).resolve_right
      (not_not.mpr he))
  · intro h a b
    apply or_iff_not_imp_left.mpr
    intro hne he
    have ha : a.val < (i.2.1.map List.toFinset).length := by simp
    have hb : b.val < (i.2.1.map List.toFinset).length := by simp
    have := (h.getElem_inj_iff (hi := ha) (hj := hb)).mp (by simpa using he)
    contradiction

private def sameLength (xs ys : B) := all2 (fun _ _ _ => true) [] xs ys

private def shape (d : B) :=
  decide (decodeNat [] < decodeNat (firstFrame (firstFrame d))) && frameLt [] (stages d) &&
    allF (fun m row => allF (fun r k => decide (decodeNat k < decodeNat r)) m row)
      (firstFrame (firstFrame d)) (stages d) && distinct d && allF sameLength (stages d) (jobs d)

private theorem sameLength_eq {xs ys : B} {X : List (List ℕ)} {Y : List ℕ}
    (hx : bitDecode xs = some X) (hy : bitDecode ys = some Y) :
    sameLength xs ys = decide (Y.length = X.length) := by
  rw [sameLength, all2_decode (Q := fun _ _ => true) hx hy (fun _ _ _ _ _ _ => rfl)]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, implies_true, and_true]
  exact eq_comm

private theorem shape_iff {d : B} {i : Input} (hf : Fields d i) (hi : indicesOk d = true) :
    shape d = true ↔ WellFormed i := by
  rw [shape, hf.machines, frameLt_decode hf.sets,
    allF_decode (Q := fun row => row.all fun k => decide (k < i.1)) hf.sets (by
      intro b row hb
      apply allF_decode hb
      intro k n hn
      rw [hf.machines, show decodeNat k = n from Option.some.inj hn]),
    allF_decode (Q := fun row => decide (row.length = i.2.1.length)) hf.rows
      (fun _ _ h => sameLength_eq hf.sets h)]
  simp only [WellFormed, StagesWellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    distinct_iff hf hi, show decodeNat [] = 0 from rfl, List.length_pos_iff, and_assoc]

/-! ### Reading a schedule from the certificate -/

private def cell (t p : B) := frameAt (afterFrame p) (frameAt (firstFrame p) t)
private def start (d p : B) := firstFrame (cell (table d) p)
private def finish (d p : B) := afterFrame (cell (table d) p)

private def taskOk (d p : B) :=
  decide (decodeNat (start d p) + decodeNat (cell (jobs d) p) = decodeNat (finish d p)) &&
    !decide (decodeNat (bound d) < decodeNat (finish d p))

private def pairOk (d p q : B) :=
  let sameJob := decide (decodeNat (firstFrame p) = decodeNat (firstFrame q))
  let sameStage := decide (decodeNat (afterFrame p) = decodeNat (afterFrame q))
  let shared := overlap (frameAt (afterFrame p) (stages d)) (frameAt (afterFrame q) (stages d))
  (sameJob && sameStage) || !(sameJob || shared) ||
    decide (decodeNat (start d p) = decodeNat (finish d p)) ||
    decide (decodeNat (start d q) = decodeNat (finish d q)) ||
    !decide (decodeNat (start d q) < decodeNat (finish d p)) ||
    !decide (decodeNat (start d p) < decodeNat (finish d q))

private def compatible (d : B) := tasks (fun z p =>
  tasks (fun y q => pairOk (firstFrame y) (afterFrame y) q) (pack z p) z) d d

private def check (d : B) := indicesOk d && shape d && tasks taskOk d d && compatible d
private def verify (q : B × B) := (bitDecode (α := Input) q.1).isSome && check (pack q.1 q.2)

private def begins (d : B) (i : Input) (j : Job i) (s : Stage i) := decodeNat (start d (key j s))
private def ends (d : B) (i : Input) (j : Job i) (s : Stage i) := decodeNat (finish d (key j s))

private theorem duration {d : B} {i : Input} (hf : Fields d i) (hw : WellFormed i)
    (j : Job i) (s : Stage i) : decodeNat (cell (jobs d) (key j s)) = processingTime i j s := by
  have hs : s.val < (i.2.2.1.get j).length := by
    rw [hw.2.2 _ (List.get_mem _ _)]
    exact s.isLt
  simp only [cell, key, pack, afterFrame_delimit, firstFrame_delimit, processingTime,
    List.getD_eq_getElem _ _ hs]
  exact Option.some.inj (readFrame (readFrame hf.rows j) ⟨s.val, hs⟩)

private theorem separated_iff (a b c e : ℕ) :
    (a = a + b ∨ c = c + e ∨ ¬c < a + b ∨ ¬a < c + e) ↔
      Disjoint (Finset.Ico a (a + b)) (Finset.Ico c (c + e)) := by
  simp only [Finset.disjoint_left, Finset.mem_Ico]
  constructor
  · intro h k h₁ h₂
    omega
  · intro h
    by_contra! hbad
    exact h (a := max a c) (by omega) (by omega)

private theorem compatible_iff {d : B} {i : Input} (hf : Fields d i) (hi : indicesOk d = true)
    (he : ∀ j s, ends d i j s = begins d i j s + processingTime i j s) :
    compatible d = true ↔ IsMPTOpenShopSchedule i.2.1 (processingTime i) (begins d i) := by
  have hp (j : Job i) (s : Stage i) (k : Job i) (t : Stage i) :
      pairOk d (key j s) (key k t) = true ↔
        ((j = k ∧ s = t) ∨ ¬(j = k ∨ ∃ a, a ∈ i.2.1.get s ∧ a ∈ i.2.1.get t)) ∨
        Disjoint (Finset.Ico (begins d i j s) (begins d i j s + processingTime i j s))
          (Finset.Ico (begins d i k t) (begins d i k t + processingTime i k t)) := by
    have he' (j : Job i) (s : Stage i) :
        decodeNat (finish d (key j s)) = decodeNat (start d (key j s)) + processingTime i j s :=
      he j s
    simp only [pairOk, he', Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', ← Bool.not_eq_true, ← separated_iff, begins, or_assoc]
    simp only [key, pack, firstFrame_delimit, afterFrame_delimit, decode_encodeNat, Fin.val_inj,
      overlap_iff (readFrame hf.sets _) (readFrame hf.sets _)]
  simp only [compatible, tasks_iff hf hi, pack, firstFrame_delimit, afterFrame_delimit, hp]
  constructor
  · intro h
    constructor
    · intro j s t hst
      exact (h j s j t).resolve_left (by simp [hst])
    · intro j s k t hne hshare
      exact (h j s k t).resolve_left (by
        rintro (⟨rfl, rfl⟩ | hn)
        · exact hne rfl
        · exact hn (.inr hshare))
  · rintro ⟨hjob, hshared⟩ j s k t
    by_cases h : j = k
    · subst k
      by_cases heq : s = t
      · exact .inl (.inl ⟨rfl, heq⟩)
      · exact .inr (hjob j s t heq)
    · by_cases hst : ∃ a, a ∈ i.2.1.get s ∧ a ∈ i.2.1.get t
      · exact .inr (hshared j s k t (by simp [h]) hst)
      · exact .inl (.inr (fun h' => h'.elim h hst))

private theorem check_iff {d : B} {i : Input} (hf : Fields d i) :
    check d = true ↔ indicesOk d = true ∧ WellFormed i ∧
      (∀ j s, ends d i j s = begins d i j s + processingTime i j s) ∧
      IsMPTOpenShopSchedule i.2.1 (processingTime i) (begins d i) ∧
      ∀ j, completionTime (processingTime i) (begins d i) j ≤ i.2.2.2 := by
  simp only [check, Bool.and_eq_true, and_assoc]
  refine and_congr_right fun hi => ?_
  rw [shape_iff hf hi]
  refine and_congr_right fun hw => ?_
  rw [tasks_iff hf hi]
  simp only [taskOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, duration hf hw, hf.deadline, completionTime,
    Finset.sup_le_iff, Finset.mem_univ, forall_true_left]
  constructor
  · rintro ⟨ht, hc⟩
    have h : ∀ j s, ends d i j s = begins d i j s + processingTime i j s := fun j s =>
      (ht j s).1.symm
    exact ⟨h, (compatible_iff hf hi h).mp hc, fun j s => (h j s).symm.le.trans (ht j s).2⟩
  · rintro ⟨h, hc, ht⟩
    exact ⟨fun j s => ⟨(h j s).symm, (h j s).le.trans (ht j s)⟩,
      (compatible_iff hf hi h).mpr hc⟩

/-! ### Polynomial time, including on malformed encodings -/

-- Select both entries in a two-element SUBSET-SUM instance. The same check handles
-- successive indices and the relation between the two endpoints of an operation.
open Cslib.Complexity.Karp in
private theorem polyEndpoints {a p b : B → B} (ha : IsPolyTime a) (hp : IsPolyTime p)
    (hb : IsPolyTime b) :
    IsPolyTime fun u => decide (decodeNat (a u) + decodeNat (p u) = decodeNat (b u)) := by
  have canonical {f : B → B} (hf : IsPolyTime f) :
      IsPolyTime fun u => encodeNat (decodeNat (f u)) := by
    simp_rw [← normalizeNat_eq_encode_decode]
    exact hf.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hs : IsPolyTime fun u => encodeSS [decodeNat (a u), decodeNat (p u)] (decodeNat (b u)) := by
    exact polyPack (canonical hb) (polyPack (canonical ha) (polyPack (canonical hp) (polyConst [])))
  have h := (StreamScan.polyPair hs (polyConst [true, true])).comp isPolyTime_ssCheck
  have test (x y z : ℕ) :
      SSVerify.ssCheck (encodeSS [x, y] z) [true, true] = decide (x + y = z) := by
    rw [Bool.eq_iff_iff, SSVerify.ssCheck_encode]
    simp [SSVerify.pick]
  simpa only [Function.comp_def, test] using h

private theorem polyIndices {d : B → B} (hd : IsPolyTime d) :
    IsPolyTime fun u => indicesOk (d u) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have l := (hd.comp g).comp f
  have cnt : IsPolyTime fun u => frameCountEq (afterFrame u) (firstFrame u) :=
    polyFrameCountEq g f
  have predOk : IsPolyTime fun u => decide (decodeNat (afterFrame u) + decodeNat [true] =
      decodeNat (firstFrame u)) := polyEndpoints g (polyConst [true]) f
  have down : IsPolyTime fun u => closed (pool (d u)) := by
    unfold closed
    apply polyAllF _ l l
    exact combine Bool.or (polyNatEq g (polyConst [])) (polyAnyF (P := fun n k =>
      decide (decodeNat k + decodeNat [true] = decodeNat n)) predOk g f)
  have s := ((hd.comp f).comp g).comp f
  have j := (((hd.comp f).comp g).comp g).comp f
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (polyDecodable_list polyDecodable_nat _ l) down)
    (polyAnyF (P := fun a k => frameCountEq k a) cnt s l))
    (polyAnyF (P := fun a k => frameCountEq k a) cnt j l)

private def Fast (P : B → B → Bool) :=
  ∀ {a b : B → B}, IsPolyTime a → IsPolyTime b → IsPolyTime fun u => P (a u) (b u)

private theorem polyEach {P : B → B → Bool} (h : Fast P) {c l xs : B → B}
    (hc : IsPolyTime c) (hl : IsPolyTime l) (hx : IsPolyTime xs) :
    IsPolyTime fun u => eachIndex P (c u) (l u) (xs u) := by
  unfold eachIndex
  apply polyAllF _ (polyPack hx hc) hl
  exact combine Bool.or (polyNotB (polyFrameLt polyAfterFrame (polyFirstFrame.comp polyFirstFrame)))
    (h (polyFirstFrame.comp polyAfterFrame)
      (polyAfterFrame.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat))

private theorem polyTasks {P : B → B → Bool} (h : Fast P) : Fast (tasks P) := by
  intro c d hc hd
  have f := polyFirstFrame
  have g := polyAfterFrame
  unfold tasks
  apply polyEach _ (polyPack hc hd) ((hd.comp g).comp f) ((((hd.comp f).comp g).comp g).comp f)
  intro z j hz hj
  have h' := hz.comp g
  apply polyEach _ (polyPack hj (hz.comp f)) ((h'.comp g).comp f) (((h'.comp f).comp g).comp f)
  intro y s hy hs
  exact h (hy.comp g) (polyPack (hy.comp f) hs)

private theorem polyMember : IsPolyTime fun u => member (firstFrame u) (afterFrame u) :=
  polyAnyF (P := fun a b => decide (decodeNat a = decodeNat b))
    (polyNatEq polyFirstFrame polyAfterFrame) polyAfterFrame polyFirstFrame

private theorem polyDistinct {d : B → B} (hd : IsPolyTime d) :
    IsPolyTime fun u => distinct (d u) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  unfold distinct
  apply polyEach _ hd ((hd.comp g).comp f) (((hd.comp f).comp g).comp f)
  intro z a hz ha
  have hs := ((hz.comp f).comp g).comp f
  apply polyEach _ (polyPack ha hs) ((hz.comp g).comp f) hs
  intro y b hy hb
  have hA := polyFrameAt (hy.comp f) (hy.comp g)
  have hB := polyFrameAt hb (hy.comp g)
  exact combine Bool.or (polyNatEq (hy.comp f) hb) (polyNotB (combine Bool.and
    (polyAllF (P := member) polyMember hB hA) (polyAllF (P := member) polyMember hA hB)))

private theorem polyShape {d : B → B} (hd : IsPolyTime d) : IsPolyTime fun u => shape (d u) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have m := (hd.comp f).comp f
  have s := ((hd.comp f).comp g).comp f
  have j := (((hd.comp f).comp g).comp g).comp f
  have hpr := polyAllF (P := fun r k => decide (decodeNat k < decodeNat r)) (polyNatLt g f) f g
  have hl : IsPolyTime fun u => sameLength (firstFrame u) (afterFrame u) :=
    polyAll2 (P := fun _ _ _ => true) ((polyConst []).comp polyIsEmpty) (polyConst []) f g
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyNatLt (polyConst []) m) (polyFrameLt (polyConst []) s))
    (polyAllF (P := fun n row => allF (fun r k => decide (decodeNat k < decodeNat r)) n row)
      hpr m s)) (polyDistinct hd)) (polyAllF (P := sameLength) hl s j)

private theorem polyCell {t p : B → B} (ht : IsPolyTime t) (hp : IsPolyTime p) :
    IsPolyTime fun u => cell (t u) (p u) :=
  polyFrameAt (hp.comp polyAfterFrame) (polyFrameAt (hp.comp polyFirstFrame) ht)

private theorem polyTaskOk : Fast taskOk := by
  intro d p hd hp
  have f := polyFirstFrame
  have g := polyAfterFrame
  have e := polyCell ((hd.comp g).comp g) hp
  have r := ((hd.comp f).comp g).comp g
  exact combine Bool.and (polyEndpoints (e.comp f) (polyCell (r.comp f) hp) (e.comp g))
    (polyNotB (polyNatLt (r.comp g) (e.comp g)))

private theorem polyPairOk {d p q : B → B} (hd : IsPolyTime d) (hp : IsPolyTime p)
    (hq : IsPolyTime q) : IsPolyTime fun u => pairOk (d u) (p u) (q u) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have s := ((hd.comp f).comp g).comp f
  have j := polyNatEq (hp.comp f) (hq.comp f)
  have st := polyNatEq (hp.comp g) (hq.comp g)
  have sh := polyAnyF (P := member) polyMember
    (polyFrameAt (hq.comp g) s) (polyFrameAt (hp.comp g) s)
  have a := polyCell ((hd.comp g).comp g) hp
  have b := polyCell ((hd.comp g).comp g) hq
  have skip := combine Bool.or (combine Bool.and j st) (polyNotB (combine Bool.or j sh))
  have empty := combine Bool.or (combine Bool.or skip (polyNatEq (a.comp f) (a.comp g)))
    (polyNatEq (b.comp f) (b.comp g))
  exact combine Bool.or (combine Bool.or empty (polyNotB (polyNatLt (b.comp f) (a.comp g))))
    (polyNotB (polyNatLt (a.comp f) (b.comp g)))

private theorem polyCheck {d : B → B} (hd : IsPolyTime d) : IsPolyTime fun u => check (d u) := by
  refine combine Bool.and (combine Bool.and (combine Bool.and (polyIndices hd) (polyShape hd))
    (polyTasks polyTaskOk hd hd)) ?_
  unfold compatible
  apply polyTasks _ hd hd
  intro z p hz hp
  apply polyTasks _ (polyPack hz hp) hz
  intro y q hy hq
  exact polyPairOk (hy.comp polyFirstFrame) (hy.comp polyAfterFrame) hq

private theorem polyVerify : IsPolyTime verify := by
  have lists := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have inst : PolyDecodable Input := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod lists (polyDecodable_prod lists polyDecodable_nat))
  have raw : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp raw
  have hw := polyAfterFrame.comp raw
  apply polyFromRaw (combine Bool.and (inst _ hx) (polyCheck (polyPack hx hw)))
  rintro ⟨x, w⟩
  simp only [show bitEncode (x, w) = pack (bitEncode x) (bitEncode w) from rfl, pack,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
    verify]

/-! ### A short certificate for every feasible schedule -/

private def tabulate {n : ℕ} (f : Fin n → B) := ((List.ofFn f).map delimit).flatten

private theorem read_tabulate {n : ℕ} (f : Fin n → B) (j : Fin n) :
    frameAt (encodeNat j.val) (tabulate f) = f j := by
  simp only [frameAt, tabulate, undelimitBlocks_flatten_delimit, decode_encodeNat]
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

private theorem length_tabulate {n : ℕ} (f : Fin n → B) (b : ℕ) (h : ∀ j, (f j).length ≤ b) :
    (tabulate f).length ≤ n * (2 * b + 1) := by
  unfold tabulate
  rw [List.length_flatten]
  have hl := List.sum_le_length_nsmul (((List.ofFn f).map delimit).map List.length) (2 * b + 1)
  simp only [List.length_map, List.length_ofFn, smul_eq_mul] at hl
  apply hl
  intro k hk
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hk
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hu
  rw [length_delimit]
  have := h j
  omega

private def witness (x : B) (i : Input) (σ : Job i → Stage i → ℕ) :=
  pack (bitEncode (List.range (x.length + 1))) (tabulate fun j : Job i =>
    tabulate fun s : Stage i => bitEncode (σ j s, σ j s + processingTime i j s))

private theorem inputBounds {x : B} {i : Input} (hx : bitDecode x = some i) :
    i.2.1.length ≤ x.length ∧ i.2.2.1.length ≤ x.length ∧ i.2.2.2.size ≤ x.length + 1 := by
  obtain ⟨m, sets, rows, K⟩ := i
  obtain ⟨a, u, rfl, _, hu⟩ := decoded_pair_parts hx
  obtain ⟨b, v, rfl, hb, hv⟩ := decoded_pair_parts hu
  obtain ⟨c, t, rfl, hc, ht⟩ := decoded_pair_parts hv
  have hs := decoded_list_length_le hb
  have hj := decoded_list_length_le hc
  have hk := Cslib.Complexity.FramedCNF.length_normalizeNat_le t
  rw [normalizeNat_eq_encode_decode, show decodeNat t = K from Option.some.inj ht,
    BinaryNatEncoding.length_encodeNat] at hk
  simp only [List.length_append, length_delimit]
  omega

private theorem short_witness {x : B} {i : Input} (hx : bitDecode x = some i)
    {σ : Job i → Stage i → ℕ} (ht : ∀ j, completionTime (processingTime i) σ j ≤ i.2.2.2) :
    (witness x i σ).length ≤ 26 * (x.length + 1) ^ 3 := by
  obtain ⟨hs, hj, hk⟩ := inputBounds hx
  let N := x.length + 1
  have hL := bounded_nat_list_encode_length_le (List.range N) N (by simp)
    (fun _ h => List.mem_range.mp h)
  let row (j : Job i) := tabulate fun s : Stage i => bitEncode (σ j s, σ j s + processingTime i j s)
  have hrow (j : Job i) : (row j).length ≤ N * (2 * (3 * N + 1) + 1) := by
    refine (length_tabulate _ (3 * N + 1) ?_).trans (Nat.mul_le_mul_right _ (by omega))
    intro s
    have he : σ j s + processingTime i j s ≤ i.2.2.2 :=
      (Finset.sup_le_iff.mp (ht j)) s (Finset.mem_univ _)
    have hend := (Nat.size_le_size he).trans hk
    have hstart := (Nat.size_le_size (Nat.le_add_right (σ j s) (processingTime i j s))).trans hend
    simp only [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have htable := (length_tabulate row _ hrow).trans (Nat.mul_le_mul_right _ (show
    i.2.2.1.length ≤ N by omega))
  change (delimit (bitEncode (List.range N)) ++ tabulate row).length ≤ 26 * N ^ 3
  rw [List.length_append, length_delimit]
  have hN : 1 ≤ N := Nat.succ_pos _
  have h₂ := Nat.le_mul_of_pos_right N hN
  have h₃ := Nat.le_mul_of_pos_right (N * N) hN
  nlinarith

private theorem complete {x : B} {i : Input} (hx : bitDecode x = some i) (hw : WellFormed i)
    {σ : Job i → Stage i → ℕ} (hs : IsMPTOpenShopSchedule i.2.1 (processingTime i) σ)
    (ht : ∀ j, completionTime (processingTime i) σ j ≤ i.2.2.2) :
    verify (x, witness x i σ) = true := by
  let d := pack x (witness x i σ)
  have hf : Fields d i := fields_of_decode (by simp only [d, pack, firstFrame_delimit, hx])
  have hl : bitDecode (pool d) = some (List.range (x.length + 1)) := by
    simp only [d, pool, pack, witness, firstFrame_delimit, afterFrame_delimit, bitDecode_bitEncode]
  have hi : indicesOk d = true := by
    obtain ⟨h₁, h₂, -⟩ := inputBounds hx
    simp only [indicesOk, Bool.and_eq_true, containsCount_iff hf.sets hl,
      containsCount_iff hf.rows hl, closed_iff hl, List.mem_range, hl, Option.isSome_some]
    refine ⟨⟨⟨trivial, ?_⟩, by omega⟩, by omega⟩
    rintro (_ | k) h
    · exact .inl rfl
    · exact .inr ⟨k, by omega, rfl⟩
  have cell_eq (j : Job i) (s : Stage i) : cell (table d) (key j s) =
      pack (encodeNat (σ j s)) (encodeNat (σ j s + processingTime i j s)) := by
    simp only [cell, table, key, d, pack, witness, afterFrame_delimit, firstFrame_delimit,
      read_tabulate]
    rfl
  have hstart : begins d i = σ := by
    funext j s
    simp only [begins, start, cell_eq, pack, firstFrame_delimit, decode_encodeNat]
  simp only [verify, hx, Option.isSome_some, Bool.true_and]
  apply (check_iff hf).mpr
  rw [hstart]
  exact ⟨hi, hw, fun j s => by simp only [ends, finish, cell_eq, pack, afterFrame_delimit,
    decode_encodeNat], hs, ht⟩

/-- **`OMPT||C_max` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem multiprocessorTaskOpenShopMakespan_mem_NP :
    multiprocessorTaskOpenShopMakespanDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 26 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [multiprocessorTaskOpenShopMakespanDec, hx, verify]
  | some i =>
    simp only [multiprocessorTaskOpenShopMakespanDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, hs, ht⟩
      exact ⟨witness x i σ, by simpa using short_witness hx ht, complete hx hw hs ht⟩
    · rintro ⟨w, -, h⟩
      have hf : Fields (pack x w) i := fields_of_decode (by rw [pack, firstFrame_delimit, hx])
      obtain ⟨-, hw, -, hs, ht⟩ := (check_iff hf).mp (Bool.and_eq_true _ _ |>.mp h).2
      exact ⟨hw, begins (pack x w) i, hs, ht⟩

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopMakespan
