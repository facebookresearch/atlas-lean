/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PreemptiveWeightedCompletionTimeWithReleaseTimesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Sigma
import Mathlib.Order.Interval.Finset.Nat

/-!
# Preemptive weighted completion time with release times belongs to NP

The certificate gives a deadline for each listed job. For each release and deadline, the
verifier checks that the jobs whose windows lie inside that interval can fit by total length.
Hall's theorem turns those tests into a schedule: each unit of work needs a distinct slot in
its window. A gap in a union of windows splits the Hall inequality into two smaller ones.
Only the proof uses individual units; the verifier sums binary numbers in paired frame scans.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PreemptiveWeightedCompletionTimeWithReleaseTimes

open WeightedCompletionTimeWithReleaseTimes
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyConst polyFromRaw polyDecode polyEncode)
open Cslib.Complexity.FramedCNF
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Finset

private abbrev Inst := WeightedCompletionTimeWithReleaseTimesInstance
private abbrev Job := ℕ × ℕ × ℕ

private def Valid (i : Inst) (d : Task i → ℕ) : Prop :=
  (∀ t, releaseTime i t < d t) ∧
  (∀ s t, releaseTime i s ≤ d t → releaseTime i s +
    (∑ j, if releaseTime i s ≤ releaseTime i j ∧ d j ≤ d t then taskLength i j else 0) ≤ d t) ∧
  ∑ t, weight i t * d t ≤ i.2

private theorem actual_valid {i : Inst} (hw : WellFormed i) {S : Task i → Finset ℕ}
    (hs : IsPreemptiveOneProcessorSchedule (taskLength i) S)
    (hr : ∀ t, ∀ u ∈ S t, releaseTime i t ≤ u)
    (hc : ∑ t, weight i t * completionTime S t ≤ i.2) : Valid i (completionTime S) := by
  have ht (j) (u) (hu : u ∈ S j) : u < completionTime S j :=
    Nat.lt_succ_of_le (le_sup (f := id) hu)
  refine ⟨fun j => ?_, fun s t hst => ?_, hc⟩
  · have hp : 0 < (S j).card := (hs.1 j).symm ▸ (hw.1 _ (List.get_mem i.1 j)).1
    obtain ⟨u, hu⟩ := card_pos.mp hp
    exact lt_of_le_of_lt (hr j u hu) (ht j u hu)
  · let F := univ.filter fun j => releaseTime i s ≤ releaseTime i j ∧
      completionTime S j ≤ completionTime S t
    have hsub : F.biUnion S ⊆ Ico (releaseTime i s) (completionTime S t) := by
      intro u hu
      obtain ⟨j, hj, hu⟩ := mem_biUnion.mp hu
      obtain ⟨-, h₁, h₂⟩ := mem_filter.mp hj
      exact mem_Ico.mpr ⟨h₁.trans (hr j u hu), (ht j u hu).trans_le h₂⟩
    have h := card_le_card hsub
    rw [card_biUnion (fun _ _ _ _ hne => hs.2 hne), Nat.card_Ico] at h
    simp only [hs.1, F, sum_filter] at h
    exact (Nat.add_le_add_left h _).trans (Nat.add_sub_of_le hst).le

private abbrev UnitOf (i : Inst) := Σ t : Task i, Fin (taskLength i t)

-- Prove the Hall inequalities by cutting at an uncovered slot, if one exists.
private theorem enough_slots {i : Inst} {d : Task i → ℕ} (hd : Valid i d)
    (s : Finset (UnitOf i)) :
    s.card ≤ (s.biUnion fun u => Ico (releaseTime i u.1) (d u.1)).card := by
  let r (u : UnitOf i) := releaseTime i u.1
  let e (u : UnitOf i) := d u.1
  let W (u : UnitOf i) := Ico (r u) (e u)
  change s.card ≤ (s.biUnion W).card
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain h | h := s.eq_empty_or_nonempty
    · simp [h]
    obtain ⟨a, ha, hmin⟩ := exists_min_image s r h
    obtain ⟨b, hb, hmax⟩ := exists_max_image s e h
    by_cases full : Ico (r a) (e b) ⊆ s.biUnion W
    · let F := univ.filter fun j => r a ≤ releaseTime i j ∧ d j ≤ e b
      have hsub : s ⊆ F.sigma (fun j => (univ : Finset (Fin (taskLength i j)))) := by
        intro u hu
        exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hmin u hu, hmax u hu⟩, mem_univ _⟩
      refine (card_le_card hsub).trans (le_trans ?_ (card_le_card full))
      have hab : r a ≤ e b := (hmin b hb).trans (hd.1 b.1).le
      have hc := hd.2.1 a.1 b.1 hab
      simp only [card_sigma, card_univ, Fintype.card_fin, F, sum_filter, Nat.card_Ico, r, e]
      exact Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hc)
    obtain ⟨k, hk, hgap⟩ := not_subset.mp full
    obtain ⟨hak, hkb⟩ := mem_Ico.mp hk
    have left (u) (hu : u ∈ s) (huk : r u ≤ k) : e u ≤ k :=
      le_of_not_gt fun hku => hgap (mem_biUnion.mpr ⟨u, hu, mem_Ico.mpr ⟨huk, hku⟩⟩)
    let P (u : UnitOf i) := r u ≤ k
    have hl := ih (s.filter P) (filter_ssubset.mpr ⟨b, hb, fun h => hkb.not_ge (left b hb h)⟩)
    have hr := ih (s.filter fun u => ¬P u) (filter_ssubset.mpr ⟨a, ha, not_not.mpr hak⟩)
    have hdis : Disjoint ((s.filter P).biUnion W) ((s.filter fun u => ¬P u).biUnion W) := by
      rw [disjoint_left]
      intro x hx hy
      obtain ⟨u, hu, hux⟩ := mem_biUnion.mp hx
      obtain ⟨v, hv, hvx⟩ := mem_biUnion.mp hy
      obtain ⟨hu, hp⟩ := mem_filter.mp hu
      exact (mem_filter.mp hv).2 ((mem_Ico.mp hvx).1.trans
        ((mem_Ico.mp hux).2.le.trans (left u hu hp)))
    have hle := Nat.add_le_add hl hr
    rw [card_filter_add_card_filter_not, ← card_union_of_disjoint hdis] at hle
    exact hle.trans (card_le_card (union_subset
      (biUnion_subset_biUnion_of_subset_left W (filter_subset _ _))
      (biUnion_subset_biUnion_of_subset_left W (filter_subset _ _))))

private theorem feasible_of_valid {i : Inst} {d : Task i → ℕ} (hd : Valid i d) :
    PreemptiveWeightedCompletionTimeWithReleaseTimesFeasible i := by
  obtain ⟨f, hf, hw⟩ := (all_card_le_biUnion_card_iff_existsInjective' _).mp (enough_slots hd)
  let S (t : Task i) := univ.image fun k : Fin (taskLength i t) => f ⟨t, k⟩
  have bounds (t) (u) (hu : u ∈ S t) : releaseTime i t ≤ u ∧ u < d t := by
    obtain ⟨k, -, rfl⟩ := mem_image.mp hu
    exact mem_Ico.mp (hw ⟨t, k⟩)
  refine ⟨S, ⟨fun t => ?_, fun t t' hne => ?_⟩, fun t u hu => (bounds t u hu).1,
    le_trans (sum_le_sum fun t _ => Nat.mul_le_mul_left _ ?_) hd.2.2⟩
  · have hinj : Function.Injective fun k : Fin (taskLength i t) => f ⟨t, k⟩ := by
      intro k l h
      simpa using hf h
    simp [S, card_image_of_injective _ hinj]
  · apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨k, -, rfl⟩ := mem_image.mp hx
    obtain ⟨l, -, he⟩ := mem_image.mp hy
    exact hne (congrArg Sigma.fst (hf he).symm)
  · have hle : (S t).sup id ≤ d t - 1 :=
      Finset.sup_le fun u hu => Nat.le_sub_one_of_lt (bounds t u hu).2
    have := hd.1 t
    unfold completionTime
    omega

/-! ### Summing a contribution for each job and deadline -/

private def jobAt (p : Bits) : Job :=
  (decodeNat (firstFrame p), decodeNat (firstFrame (afterFrame p)),
    decodeNat (afterFrame (afterFrame p)))

private theorem jobAt_eq {p : Bits} {j : Job} (h : bitDecode p = some j) : jobAt p = j := by
  obtain ⟨hl, hrest⟩ := decode_pair_fields h
  obtain ⟨hr, hw⟩ := decode_pair_fields hrest
  exact Prod.ext (Option.some.inj hl) (Prod.ext (Option.some.inj hr) (Option.some.inj hw))

-- With `cost` false the context holds the endpoints of the interval being tested.
private def term (cost : Bool) (c : Bits) (j : Job) (d : ℕ) : ℕ :=
  if cost then j.2.2 * d else
    if decodeNat (firstFrame c) ≤ j.2.1 ∧ d ≤ decodeNat (afterFrame c) then j.1 else 0

private def pack (c x y a : Bits) := delimit c ++ (delimit x ++ (delimit y ++ a))

private def acc (s : Bits) := afterFrame (afterFrame (afterFrame s))

private def advance (cost : Bool) (s : Bits) :=
  let c := firstFrame s
  let x := firstFrame (afterFrame s)
  let y := firstFrame (afterFrame (afterFrame s))
  if x.isEmpty then s else
    pack c (afterFrame x) (afterFrame y) (encodeNat (decodeNat (acc s) +
      term cost c (jobAt (firstFrame x)) (decodeNat (firstFrame y))))

private def total (cost : Bool) (c x y : Bits) : Bits :=
  let s := pack c x y []
  acc ((advance cost)^[(bitEncode s).length + 1] s)

private theorem binary_size (v : Bits) : (decodeNat v).size ≤ v.length + 1 := by
  simpa only [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat] using
    length_normalizeNat_le v

private theorem term_size (cost : Bool) (c p q : Bits) :
    (term cost c (jobAt p) (decodeNat q)).size ≤ p.length + q.length + 2 := by
  have := length_frames p
  have := length_frames (afterFrame p)
  unfold term
  split
  · simp only [jobAt]
    have mul (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
      rw [Nat.size_le, pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) (Nat.lt_size_self _)
    apply (mul _ _).trans
    have := binary_size (afterFrame (afterFrame p))
    have := binary_size q
    omega
  · split
    · simp only [jobAt]
      have := binary_size (firstFrame p)
      omega
    · simp

private theorem advance_bound (cost : Bool) (s : Bits) :
    (bitEncode (advance cost s)).length ≤ (bitEncode s).length + 24 := by
  rw [length_bitEncode_bits, length_bitEncode_bits]
  have add (a b : ℕ) : (a + b).size ≤ a.size + b.size + 1 := by
    rw [Nat.size_le, pow_succ]
    have ha := (Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_add_right a.size b.size))
    have hb := (Nat.lt_size_self b).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_add_left b.size a.size))
    omega
  let x := firstFrame (afterFrame s)
  let y := firstFrame (afterFrame (afterFrame s))
  have := length_frames s
  have := length_frames (afterFrame s)
  have := length_frames (afterFrame (afterFrame s))
  have := length_frames x
  have := length_frames y
  have := binary_size (acc s)
  have := term_size cost (firstFrame s) (firstFrame x) (firstFrame y)
  have := add (decodeNat (acc s)) (term cost (firstFrame s) (jobAt (firstFrame x))
    (decodeNat (firstFrame y)))
  simp only [advance, pack]
  split
  · omega
  · simp only [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
    unfold acc at *
    dsimp only [x, y] at *
    omega

private theorem polyTotal (cost : Bool) {c x y : Bits → Bits} (hc : IsPolyTime c)
    (hx : IsPolyTime x) (hy : IsPolyTime y) : IsPolyTime fun s => total cost (c s) (x s) (y s) := by
  have hX := polyAfterFrame.comp polyFirstFrame
  have hY := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have hA : IsPolyTime acc := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hj := hX.comp polyFirstFrame
  have hd := hY.comp polyFirstFrame
  have ht : IsPolyTime fun s => encodeNat (decodeNat (acc s) + term cost (firstFrame s)
      (jobAt (firstFrame (firstFrame (afterFrame s))))
      (decodeNat (firstFrame (firstFrame (afterFrame (afterFrame s)))))) := by
    cases cost with
    | true =>
      have h := polyEncodeAdd hA (polyEncodeMul ((hj.comp polyAfterFrame).comp polyAfterFrame) hd)
      convert h using 2 with s
      simp [term, jobAt]
    | false =>
      have h := combine Bool.and
        (polyNotB (polyNatLt ((hj.comp polyAfterFrame).comp polyFirstFrame)
          (polyFirstFrame.comp polyFirstFrame)))
        (polyNotB (polyNatLt (polyFirstFrame.comp polyAfterFrame) hd))
      convert polyIte h (polyEncodeAdd hA (hj.comp polyFirstFrame))
        (polyEncodeAdd hA (polyConst [])) using 2 with s
      simp only [term, Bool.false_eq_true, ite_false]
      split <;> rename_i hcond <;> simp only [jobAt] at hcond <;>
        simp [hcond, jobAt, show decodeNat [] = 0 from rfl]
  have hs : IsPolyTime (advance cost) :=
    polyIte (hX.comp polyIsEmpty) (polyDecode polyEncode)
      (polyPack polyFirstFrame (polyPack (hX.comp polyAfterFrame)
        (polyPack (hY.comp polyAfterFrame) ht)))
  exact ((polyPack hc (polyPack hx (polyPack hy (polyConst [])))).comp
    (hs.iterate 24 (advance_bound cost))).comp hA

private theorem total_eq (cost : Bool) (c : Bits) {x y : Bits} {jobs : List Job} {ds : List ℕ}
    (hx : bitDecode x = some jobs) (hy : bitDecode y = some ds) (hl : jobs.length = ds.length) :
    decodeNat (total cost c x y) = ((jobs.zip ds).map fun z => term cost c z.1 z.2).sum := by
  have hn := decoded_list_length_le hx
  suffices run : ∀ (n : ℕ) (a : Bits), jobs.length ≤ n →
      decodeNat (acc ((advance cost)^[n] (pack c x y a))) = decodeNat a +
        ((jobs.zip ds).map fun z => term cost c z.1 z.2).sum by
    unfold total
    rw [run _ [] (by simp only [length_bitEncode_bits, pack, List.length_append, length_delimit];
                     omega)]
    exact Nat.zero_add _
  clear hn
  change (undelimitBlocks x).bind (List.mapM bitDecode) = _ at hx
  obtain ⟨xs, hxs, hj⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨ys, hys, rfl⟩ := Option.map_eq_some_iff.mp ((decode_list_nat y).symm.trans hy)
  rw [blocks_decode_sound hxs, blocks_decode_sound hys]
  clear hxs hys hx hy
  replace hj := List.mapM_eq_some_iff_forall₂.mp hj
  induction hj generalizing ys with
  | nil =>
    intro n a _
    rw [Function.iterate_fixed (f := advance cost) (by simp [advance, pack])]
    simp [acc, pack]
  | @cons p j ps js hp _ ih =>
    cases ys with
    | nil => simp at hl
    | cons q qs =>
      intro n a hn
      cases n with
      | zero => simp at hn
      | succ n =>
        simp only [List.length_cons, List.map_cons, Nat.succ.injEq] at hl
        rw [Function.iterate_succ_apply]
        have step (u v : Bits) : advance cost (pack c (delimit p ++ u) (delimit q ++ v) a) =
            pack c u v (encodeNat (decodeNat a + term cost c j (decodeNat q))) := by
          have hne : (delimit p ++ u).isEmpty = false := by cases p <;> rfl
          simp only [advance, acc, pack, firstFrame_delimit, afterFrame_delimit, hne,
            Bool.false_eq_true, ite_false, jobAt_eq hp]
        simp only [List.map_cons, List.flatten_cons, step, List.zip_cons_cons, List.sum_cons]
        rw [ih qs hl n _ (Nat.le_of_succ_le_succ hn)]
        rw [decode_encodeNat, Nat.add_assoc]

/-! ### Checks on raw inputs -/

private def fieldsOK (_ p q : Bits) :=
  !decide (decodeNat (firstFrame p) < 1) && !decide (decodeNat (afterFrame (afterFrame p)) < 1) &&
    decide (decodeNat (firstFrame (afterFrame p)) < decodeNat q)

-- `c` carries a release followed by the two lists. Ignore reversed intervals.
private def intervalOK (c q : Bits) :=
  let a := firstFrame c
  let x := firstFrame (afterFrame c)
  let y := afterFrame (afterFrame c)
  let z := total false (delimit a ++ q) x y
  decide (decodeNat q < decodeNat a) ||
    !decide (decodeNat q < decodeNat (encodeNat (decodeNat a + decodeNat z)))

private def releaseOK (c p : Bits) :=
  allF intervalOK (delimit (firstFrame (afterFrame p)) ++ c) (afterFrame c)

private def raw (x y k : Bits) :=
  all2 fieldsOK [] x y && !decide (decodeNat k < 1) &&
    !decide (decodeNat k < decodeNat (total true [] x y)) &&
    allF releaseOK (delimit x ++ y) x

private def verify (q : Bits × Bits) :=
  (bitDecode (α := Inst) q.1).isSome && (bitDecode (α := List ℕ) q.2).isSome &&
    raw (firstFrame q.1) q.2 (afterFrame q.1)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hi := polyFirstFrame.comp hu
  have hx := hi.comp polyFirstFrame
  have hk := hi.comp polyAfterFrame
  have hy := polyAfterFrame.comp hu
  have hinst : PolyDecodable Inst := polyDecodable_prod (polyDecodable_list
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    polyDecodable_nat
  have hpos {f : Bits → Bits} (hf : IsPolyTime f) :
      IsPolyTime fun s => !decide (decodeNat (f s) < 1) :=
    polyNotB (polyNatLt hf (polyConst [true]))
  have hf : IsPolyTime fun s => fieldsOK (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
    have hp := polyAfterFrame.comp polyFirstFrame
    exact combine Bool.and (combine Bool.and (hpos (hp.comp polyFirstFrame))
      (hpos ((hp.comp polyAfterFrame).comp polyAfterFrame)))
      (polyNatLt ((hp.comp polyAfterFrame).comp polyFirstFrame)
        (polyAfterFrame.comp polyAfterFrame))
  have hw : IsPolyTime fun s => intervalOK (firstFrame s) (afterFrame s) := by
    have ha := polyFirstFrame.comp polyFirstFrame
    have hl := polyFirstFrame.comp polyAfterFrame
    have hz := polyTotal false (polyPack ha polyAfterFrame) (hl.comp polyFirstFrame)
      (hl.comp polyAfterFrame)
    exact combine Bool.or (polyNatLt polyAfterFrame ha)
      (polyNotB (polyNatLt polyAfterFrame (polyEncodeAdd ha hz)))
  have hr : IsPolyTime fun s => releaseOK (firstFrame s) (afterFrame s) :=
    polyAllF (P := intervalOK) hw (polyPack ((polyAfterFrame.comp polyAfterFrame).comp
      polyFirstFrame) polyFirstFrame) (polyFirstFrame.comp polyAfterFrame)
  have hraw := combine Bool.and (combine Bool.and (combine Bool.and
    (polyAll2 (P := fieldsOK) hf (polyConst []) hx hy) (hpos hk))
    (polyNotB (polyNatLt hk (polyTotal true (polyConst []) hx hy))))
    (polyAllF (P := releaseOK) hr (polyPack hx hy) hx)
  refine polyFromRaw (combine Bool.and (combine Bool.and (hinst _ hi)
    (polyDecodable_list polyDecodable_nat _ hy)) hraw) ?_
  rintro ⟨x, y⟩
  have he : bitEncode (x, y) = delimit (bitEncode x) ++ bitEncode y := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify, raw]

private theorem zip_deadlines (jobs : List Job) (d : Fin jobs.length → ℕ) :
    jobs.zip (List.ofFn d) = List.ofFn (fun t => (jobs.get t, d t)) := by
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    simp

private theorem fields_eq {x y : Bits} {jobs : List Job} {ds : List ℕ}
    (hx : bitDecode x = some jobs) (hy : bitDecode y = some ds) :
    all2 fieldsOK [] x y = true ↔ jobs.length = ds.length ∧
      ∀ z ∈ jobs.zip ds, (0 < z.1.1 ∧ 0 < z.1.2.2) ∧ z.1.2.1 < z.2 := by
  rw [all2_decode (Q := fun j d => decide ((0 < j.1 ∧ 0 < j.2.2) ∧ j.2.1 < d)) hx hy]
  · simp
  · intro p q j d hp hq
    have h := jobAt_eq hp
    have he : decodeNat q = d := Option.some.inj hq
    subst j d
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    simp only [fieldsOK, jobAt, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, not_lt, Nat.succ_le_iff]

private def Fits (i : Inst) (d : Task i → ℕ) (a b : ℕ) : Prop :=
  a ≤ b → a + (∑ j, if a ≤ releaseTime i j ∧ d j ≤ b then taskLength i j else 0) ≤ b

private theorem windows_eq {i : Inst} {d : Task i → ℕ} {x y : Bits}
    (hx : bitDecode x = some i.1) (hy : bitDecode y = some (List.ofFn d)) :
    allF releaseOK (delimit x ++ y) x = true ↔ ∀ s t, Fits i d (releaseTime i s) (d t) := by
  classical
  have hl : i.1.length = (List.ofFn d).length := by simp
  have inner (a q : Bits) : intervalOK (delimit a ++ (delimit x ++ y)) q = true ↔
      Fits i d (decodeNat a) (decodeNat q) := by
    simp only [intervalOK, firstFrame_delimit, afterFrame_delimit, decode_encodeNat,
      total_eq _ _ hx hy hl,
      zip_deadlines, List.map_ofFn, List.sum_ofFn, Function.comp_apply, term, Bool.false_eq_true,
      ite_false, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
      not_lt, or_iff_not_imp_left]
    rfl
  have outer (p : Bits) (j : Job) (hp : bitDecode p = some j) :
      releaseOK (delimit x ++ y) p = decide (∀ t, Fits i d j.2.1 (d t)) := by
    simp only [releaseOK, afterFrame_delimit, ← jobAt_eq hp]
    rw [allF_decode (Q := fun b => decide (Fits i d (jobAt p).2.1 b)) hy]
    · rw [Bool.eq_iff_iff]
      simp [List.mem_ofFn]
    · intro q b hq
      have he : decodeNat q = b := Option.some.inj hq
      subst b
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      exact inner _ _
  rw [allF_decode (Q := fun j => decide (∀ t, Fits i d j.2.1 (d t))) hx outer]
  simp only [List.all_eq_true, decide_eq_true_eq, List.forall_mem_iff_get]
  rfl

private theorem raw_eq {i : Inst} {d : Task i → ℕ} {x y k : Bits}
    (hx : bitDecode x = some i.1) (hy : bitDecode y = some (List.ofFn d))
    (hk : decodeNat k = i.2) : raw x y k = true ↔ WellFormed i ∧ Valid i d := by
  have hl : i.1.length = (List.ofFn d).length := by simp
  simp only [raw, Bool.and_eq_true]
  rw [fields_eq hx hy, windows_eq (i := i) hx hy, total_eq _ _ hx hy hl, hk, zip_deadlines]
  have hall (P : Job × ℕ → Prop) :
      (∀ z ∈ List.ofFn (fun t => (i.1.get t, d t)), P z) ↔ ∀ t, P (i.1.get t, d t) := by
    simp [List.mem_ofFn]
  simp only [List.length_ofFn, true_and, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    List.map_ofFn, List.sum_ofFn, Function.comp_apply, term, ite_true, hall]
  simp only [WellFormed, Valid, releaseTime, taskLength, weight, Fits, List.forall_mem_iff_get,
    Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero, forall_and]
  tauto

private theorem cert_bound {i : Inst} {d : Task i → ℕ} {x : Bits}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hd : Valid i d) :
    (bitEncode (List.ofFn d)).length ≤ 4 * (x.length + 1) ^ 2 := by
  have hlen := decoded_fst_list_length_le hx
  have hk : i.2.size ≤ x.length + 1 := by
    have he : decodeNat (afterFrame x) = i.2 := Option.some.inj (decode_pair_fields hx).2
    rw [← he]
    have := length_frames x
    have := binary_size (afterFrame x)
    omega
  apply (list_nat_encode_length_le _ (x.length + 1) ?_).trans
  · rw [List.length_ofFn]
    nlinarith
  intro b hb
  obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hb
  have hp : 0 < weight i t := (hw.1 _ (List.get_mem i.1 t)).2
  have hs := single_le_sum (f := fun j => weight i j * d j) (fun _ _ => Nat.zero_le _)
    (mem_univ t)
  exact (Nat.size_le_size ((Nat.le_mul_of_pos_left _ hp).trans (hs.trans hd.2.2))).trans hk

/-- **PREEMPTIVE SEQUENCING TO MINIMIZE WEIGHTED COMPLETION TIME WITH RELEASE TIMES belongs to
NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem preemptiveWeightedCompletionTimeWithReleaseTimes_mem_NP :
    preemptiveWeightedCompletionTimeWithReleaseTimesDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 4 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [preemptiveWeightedCompletionTimeWithReleaseTimesDec, hx, verify]
  | some i =>
    obtain ⟨hj, hk⟩ := decode_pair_fields hx
    have he : decodeNat (afterFrame x) = i.2 := Option.some.inj hk
    simp only [preemptiveWeightedCompletionTimeWithReleaseTimesDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, S, hs, hr, hc⟩
      have hd := actual_valid hw hs hr hc
      refine ⟨bitEncode (List.ofFn (completionTime S)), ?_, ?_⟩
      · simpa using cert_bound hx hw hd
      · have hy := bitDecode_bitEncode (List.ofFn (completionTime S))
        simpa only [verify, hx, hy, Option.isSome_some, Bool.true_and] using
          (raw_eq (i := i) hj hy he).mpr ⟨hw, hd⟩
    · rintro ⟨y, -, hv⟩
      cases hy : bitDecode (α := List ℕ) y with
      | none => simp [verify, hy] at hv
      | some ds =>
        simp only [verify, hx, hy, Option.isSome_some, Bool.true_and] at hv
        have hcheck := hv
        simp only [raw, Bool.and_eq_true, fields_eq hj hy] at hcheck
        have hl := hcheck.1.1.1.1
        let d : Task i → ℕ := fun t => ds.get (Fin.cast hl t)
        have hds : ds = List.ofFn d := (List.ofFn_get ds).symm.trans (List.ofFn_congr hl.symm _)
        rw [hds] at hy
        obtain ⟨hw, hd⟩ := (raw_eq (i := i) hj hy he).mp hv
        exact ⟨hw, feasible_of_valid hd⟩

end MetaMathlibExt.Complexity.NPComplete.PreemptiveWeightedCompletionTimeWithReleaseTimes
