/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeProcessorNoWaitFlowShopDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Forall2
import Mathlib.Tactic.FinCases

/-!
# Three-processor no-wait flow-shop scheduling belongs to NP

A certificate lists one row per job in input order. The four binary times in a row are the
three starts and the final finish. Three additions check that each finish is the next boundary,
and comparisons check the deadline and separation on each processor. Distinct jobs must have
distinct starts even when some durations vanish.

To check all pairs without enumerating job indices, first reject repeated raw rows, then exempt
only bit-identical rows from the separation test. Different encodings of equal start times are
therefore not a way around injectivity. For an input of length `n`, each of the at most `n` jobs
needs four numbers of at most `n + 1` bits apiece, giving `n (16 n + 25)` bits including framing.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorNoWaitFlowShop

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open NoWaitFlowShopScheduling (NoWaitFlowShopSchedulingInstance NoWaitFlowShopSchedulingFeasible
  taskLength)
open ResourceConstrainedScheduling (blocks_of_decode polyAddEq size_decodeNat_le)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyPair polyDelimit polyBlocks unframeBits)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool

private def fieldNat (r : Bits) (p : ℕ) : ℕ := decodeNat (frameAt (encodeNat p) r)

private def onThree (f : ℕ → Bool) : Bool := f 0 && f 1 && f 2

private theorem onThree_iff (f : ℕ → Bool) : onThree f = true ↔ ∀ p : Fin 3, f p = true := by
  simp [onThree, Fin.forall_fin_succ, and_assoc]

private def rowCheck (d job r : Bits) : Bool :=
  frameCountEq (encodeNat 3) job && frameCountEq (encodeNat 4) r && onThree fun p =>
    decide (fieldNat r p + fieldNat job p = fieldNat r (p + 1)) &&
      !decide (decodeNat d < fieldNat r (p + 1))

-- On two frames, asking that each multiplicity be at least two tests exact raw equality.
private def sameRow (r s : Bits) : Bool :=
  FrameCount.countCheck true (delimit r ++ delimit s) [true, true]

private def compatible (r s : Bits) : Bool :=
  sameRow r s || onThree fun p =>
    !decide (fieldNat r p = fieldNat s p) &&
      (!decide (fieldNat r p < fieldNat s p) || !decide (fieldNat s p < fieldNat r (p + 1)))

private def check (x w : Bits) : Bool :=
  decide (decodeNat (firstFrame x) = decodeNat (encodeNat 3)) &&
    decide (decodeNat [] < decodeNat (afterFrame (afterFrame x))) &&
    all2 rowCheck (afterFrame (afterFrame x)) (firstFrame (afterFrame x)) w &&
    FrameCount.countCheck false w [true, true] &&
    allF (fun rows r => allF compatible r rows) w w

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := NoWaitFlowShopSchedulingInstance) q.1).isSome && check q.1 q.2

/-! ### Polynomial time on raw input, including malformed strings -/

private theorem polyThree {f : Bits → ℕ → Bool} (h : ∀ p, IsPolyTime fun s => f s p) :
    IsPolyTime fun s => onThree (f s) :=
  combine Bool.and (combine Bool.and (h 0) (h 1)) (h 2)

private theorem polyRow : IsPolyTime fun s => rowCheck (firstFrame s)
    (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hj := polyAfterFrame.comp polyFirstFrame
  have hr := polyAfterFrame.comp polyAfterFrame
  refine combine Bool.and (combine Bool.and (polyFrameCountEq (polyConst (encodeNat 3)) hj)
    (polyFrameCountEq (polyConst (encodeNat 4)) hr)) ?_
  apply polyThree
  intro p
  have hf := polyFrameAt (polyConst (encodeNat (p + 1))) hr
  exact combine Bool.and (polyAddEq (polyFrameAt (polyConst (encodeNat p)) hr)
    (polyFrameAt (polyConst (encodeNat p)) hj) hf) (polyNotB (polyNatLt polyFirstFrame hf))

private theorem polyCompatible : IsPolyTime fun s => compatible (firstFrame s) (afterFrame s) := by
  have he := (polyPair (polyPack polyFirstFrame (polyAfterFrame.comp polyDelimit))
    (polyConst [true, true])).comp (FrameCount.isPolyTime_countCheck true)
  refine combine Bool.or he ?_
  apply polyThree
  intro p
  have hr := polyFrameAt (polyConst (encodeNat p)) polyFirstFrame
  have hs := polyFrameAt (polyConst (encodeNat p)) polyAfterFrame
  have ht := polyFrameAt (polyConst (encodeNat (p + 1))) polyFirstFrame
  exact combine Bool.and (polyNotB (polyNatEq hr hs))
    (combine Bool.or (polyNotB (polyNatLt hr hs)) (polyNotB (polyNatLt hs ht)))

private theorem polyCheck {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => check (x s) (w s) := by
  have hrest := hx.comp polyAfterFrame
  have hd := hrest.comp polyAfterFrame
  have hps : IsPolyTime fun s => allF compatible (afterFrame s) (firstFrame s) :=
    polyAllF polyCompatible polyAfterFrame polyFirstFrame
  have hp := polyAllF (P := fun rows r => allF compatible r rows) hps hw hw
  have hu := (polyPair hw (polyConst [true, true])).comp (FrameCount.isPolyTime_countCheck false)
  have hrows := polyAll2 polyRow hd (hrest.comp polyFirstFrame) hw
  have hm := polyNatEq (hx.comp polyFirstFrame) (polyConst (encodeNat 3))
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and hm (polyNatLt (polyConst []) hd)) hrows) hu) hp

private theorem polyVerify : IsPolyTime verify := by
  have h : PolyDecodable NoWaitFlowShopSchedulingInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)) polyDecodable_nat)
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  refine polyFromRaw (combine Bool.and (h _ hx) (polyCheck hx (polyAfterFrame.comp hu))) ?_
  rintro ⟨x, w⟩
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### Reading the checks -/

private theorem fieldNat_eq {b : Bits} {l : List ℕ} (h : bitDecode b = some l)
    {p : ℕ} (hp : p < l.length) : fieldNat b p = l.getD p 0 := by
  have he := frameAt_decode h (j := encodeNat p) (by rwa [decode_encodeNat])
  simp only [decode_encodeNat] at he
  rw [List.getD_eq_getElem _ _ hp]
  exact Option.some.inj he

private theorem sameRow_iff (r s : Bits) : sameRow r s = true ↔ r = s := by
  have e : delimit r ++ delimit s = ([r, s].map delimit).flatten := by simp
  rw [sameRow, e, FrameCount.countCheck, undelimitBlocks_flatten_delimit]
  by_cases h : r = s
  · subst s; simp
  · simp [List.count_cons, h, Ne.symm h]

private theorem distinct_iff (rs : List Bits) :
    FrameCount.countCheck false (rs.map delimit).flatten [true, true] = true ↔ rs.Nodup := by
  rw [FrameCount.countCheck, undelimitBlocks_flatten_delimit]
  simp only [List.all_eq_true, List.length_cons, List.length_nil, beq_iff_eq,
    decide_eq_false_iff_not, List.nodup_iff_count_eq_one]
  exact forall_congr' fun r => forall_congr' fun hr => by
    have := List.one_le_count_iff.mpr hr
    omega

private theorem compatible_iff {r s : Bits} (h : r ≠ s) : compatible r s = true ↔
    ∀ p : Fin 3, fieldNat r p ≠ fieldNat s p ∧
      (fieldNat r p < fieldNat s p → fieldNat r (p.val + 1) ≤ fieldNat s p) := by
  rw [compatible, Bool.or_eq_true, sameRow_iff, or_iff_right h, onThree_iff]
  apply forall_congr'
  intro p
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    not_lt, imp_iff_not_or]

private def RowSpec (D : ℕ) (job : List ℕ) (r : Bits) : Prop :=
  job.length = 3 ∧ frameCountEq (encodeNat 4) r = true ∧
    ∀ p : Fin 3, fieldNat r p + job.getD p 0 = fieldNat r (p.val + 1) ∧
      fieldNat r (p.val + 1) ≤ D

private theorem rowCheck_iff {d job r : Bits} {l : List ℕ} (hj : bitDecode job = some l) :
    rowCheck d job r = true ↔ RowSpec (decodeNat d) l r := by
  rw [RowSpec, rowCheck, Bool.and_eq_true, Bool.and_eq_true, frameCountEq_decode hj,
    decode_encodeNat, decide_eq_true_eq, and_assoc, onThree_iff]
  refine and_congr_right fun hl => and_congr_right fun _ => forall_congr' fun p => ?_
  simp [fieldNat_eq hj (p := p.val) (by rw [hl]; exact p.isLt)]

private theorem rows_iff {d b : Bits} {jobs : List (List ℕ)} (hb : bitDecode b = some jobs)
    (rs : List Bits) : all2 rowCheck d b (rs.map delimit).flatten = true ↔
      rs.length = jobs.length ∧ ∀ j (hj : j < jobs.length) (hr : j < rs.length),
        RowSpec (decodeNat d) jobs[j] rs[j] := by
  obtain ⟨bs, rfl, hbs⟩ := blocks_of_decode hb
  rw [all2_frames, Bool.and_eq_true, decide_eq_true_eq, hbs.length_eq, eq_comm,
    List.all_eq_true, List.forall_mem_iff_getElem]
  simp only [List.length_zip, hbs.length_eq, List.getElem_zip]
  constructor
  · rintro ⟨hl, h⟩
    refine ⟨hl, fun j hj hr => ?_⟩
    have hj' : j < bs.length := by rwa [hbs.length_eq]
    exact (rowCheck_iff (hbs.get hj' hj)).mp (h j (lt_min hj hr))
  · rintro ⟨hl, h⟩
    refine ⟨hl, fun j hj => ?_⟩
    obtain ⟨hj, hr⟩ := lt_min_iff.mp hj
    have hj' : j < bs.length := by rwa [hbs.length_eq]
    exact (rowCheck_iff (hbs.get hj' hj)).mpr (h j hj hr)

private theorem check_iff {x : Bits} {m D : ℕ} {jobs : List (List ℕ)}
    (hx : bitDecode x = some (m, jobs, D)) (rs : List Bits) :
    check x (rs.map delimit).flatten = true ↔
      m = 3 ∧ 0 < D ∧ rs.length = jobs.length ∧
      (∀ j (hj : j < jobs.length) (hr : j < rs.length), RowSpec D jobs[j] rs[j]) ∧
      rs.Nodup ∧ ∀ r ∈ rs, ∀ s ∈ rs, compatible r s = true := by
  obtain ⟨hm, hrest⟩ := decode_pair_fields hx
  obtain ⟨hb, hd⟩ := decode_pair_fields hrest
  have hm' : decodeNat (firstFrame x) = m := Option.some.inj hm
  have hd' : decodeNat (afterFrame (afterFrame x)) = D := Option.some.inj hd
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, hm', decode_encodeNat,
    show decodeNat [] = 0 from rfl, rows_iff hb, hd', distinct_iff, allF,
    undelimitBlocks_flatten_delimit, List.all_eq_true, and_assoc]

/-! ### Soundness -/

private theorem sound {x w : Bits} {m D : ℕ} {jobs : List (List ℕ)}
    (hx : bitDecode x = some (m, jobs, D)) (hc : check x w = true) :
    WellFormed (m, jobs, D) ∧ NoWaitFlowShopSchedulingFeasible (m, jobs, D) := by
  have hw : ∃ rs, w = (List.map delimit rs).flatten := by
    cases hu : undelimitBlocks w with
    | none => simp [check, FrameCount.countCheck, hu] at hc
    | some rs => exact ⟨rs, blocks_decode_sound hu⟩
  obtain ⟨rs, rfl⟩ := hw
  obtain ⟨rfl, hd, hl, hrows, hnd, hpairs⟩ := (check_iff hx rs).mp hc
  let r (j : Fin jobs.length) := rs.get (j.cast hl.symm)
  have hrow (j : Fin jobs.length) : RowSpec D (jobs.get j) (r j) :=
    hrows j j.isLt (by rw [hl]; exact j.isLt)
  have hlen : ∀ job ∈ jobs, job.length = 3 := List.forall_mem_iff_get.mpr fun j => (hrow j).1
  let σ (p : Fin 3) (j : Fin jobs.length) := fieldNat (r j) p
  have hstep (p : Fin 3) (j : Fin jobs.length) :
      σ p j + taskLength (3, jobs, D) p j = fieldNat (r j) (p.val + 1) :=
    ((hrow j).2.2 p).1
  have hsep (j k : Fin jobs.length) (hne : j ≠ k) (p : Fin 3) :
      σ p j ≠ σ p k ∧ (σ p j < σ p k → fieldNat (r j) (p.val + 1) ≤ σ p k) := by
    have hne' : r j ≠ r k := by
      intro he
      have he' := List.nodup_iff_injective_get.mp hnd he
      exact hne (Fin.ext (congrArg (fun a : Fin rs.length => a.val) he'))
    exact (compatible_iff hne').mp (hpairs (r j) (List.get_mem ..) (r k) (List.get_mem ..)) p
  have hn (j : Fin jobs.length) (p q : Fin 3) (he : q.val = p.val + 1) :
      σ q j = σ p j + taskLength (3, jobs, D) p j := by
    rw [hstep]
    exact congrArg (fieldNat (r j)) he
  refine ⟨⟨⟨Nat.succ_pos 2, hlen, hd⟩, rfl⟩, σ, ⟨⟨?_, ?_, ?_, ?_⟩,
    fun j p q he => (hn j p q he).symm.le⟩, hn⟩
  · intro p j k he
    by_contra hne
    exact (hsep j k hne p).1 he
  · intro p j k hlt
    have hne : k ≠ j := fun he => (ne_of_lt hlt) (congrArg (σ p) he)
    rw [hstep]
    exact (hsep k j hne p).2 hlt
  · intro j p q hpq
    have h₀ := hn j 0 1 rfl
    have h₁ := hn j 1 2 rfl
    apply Set.disjoint_left.mpr
    intro t ht ht'
    change Fin 3 at p q
    simp only [Set.mem_Ico] at ht ht'
    have cases3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
    rcases cases3 p with rfl | rfl | rfl <;> rcases cases3 q with rfl | rfl | rfl <;>
      first | exact hpq rfl | omega
  · intro p j
    rw [hstep]
    exact ((hrow j).2.2 p).2

/-! ### A short certificate from a schedule -/

private theorem length_bound {x : Bits} {jobs : List (List ℕ)} {D : ℕ}
    (hx : bitDecode x = some (3, jobs, D)) (times : Fin jobs.length → List ℕ)
    (hl : ∀ j, (times j).length = 4) (hd : ∀ j, ∀ t ∈ times j, t ≤ D) :
    (((List.ofFn fun j => bitEncode (times j)).map delimit).flatten).length ≤
      x.length * (2 * (4 * (2 * (x.length + 1) + 1)) + 1) := by
  have hj := decoded_middle_list_length_le hx
  have hs : D.size ≤ x.length + 1 := by
    obtain ⟨m, rest, rfl, -, hrest⟩ := decoded_pair_parts hx
    obtain ⟨b, d, rfl, -, hD⟩ := decoded_pair_parts hrest
    have he : decodeNat d = D := Option.some.inj hD
    have := size_decodeNat_le d
    rw [he] at this
    simp only [List.length_append]
    omega
  rw [List.length_flatten]
  refine (List.sum_le_length_nsmul _ (2 * (4 * (2 * (x.length + 1) + 1)) + 1) ?_).trans ?_
  · intro n hn
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hn
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
    rw [length_delimit]
    have h := list_nat_encode_length_le (times j) (x.length + 1)
      fun t ht => (Nat.size_le_size (hd j t ht)).trans hs
    rw [hl] at h
    omega
  · simp only [List.length_map, List.length_ofFn, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hj

private theorem complete {x : Bits} {m D : ℕ} {jobs : List (List ℕ)}
    (hx : bitDecode x = some (m, jobs, D)) (hw : WellFormed (m, jobs, D))
    (hf : NoWaitFlowShopSchedulingFeasible (m, jobs, D)) :
    ∃ w : Bits, w.length ≤ x.length * (2 * (4 * (2 * (x.length + 1) + 1)) + 1) ∧
      check x w = true := by
  obtain ⟨⟨-, hlen, hd⟩, hm⟩ := hw
  change m = 3 at hm
  subst m
  obtain ⟨σ, ⟨⟨hinj, hsep, -, hend⟩, -⟩, hn⟩ := hf
  change Fin 3 → Fin jobs.length → ℕ at σ
  let times (j : Fin jobs.length) :=
    [σ 0 j, σ 1 j, σ 2 j, σ 2 j + taskLength (3, jobs, D) 2 j]
  let r (j : Fin jobs.length) := bitEncode (times j)
  have start (j : Fin jobs.length) (p : Fin 3) : fieldNat (r j) p = σ p j := by
    rw [fieldNat_eq (bitDecode_bitEncode (times j)) (show p.val < 4 by omega)]
    fin_cases p <;> rfl
  have finish (j : Fin jobs.length) (p : Fin 3) :
      fieldNat (r j) (p.val + 1) = σ p j + taskLength (3, jobs, D) p j := by
    rw [fieldNat_eq (bitDecode_bitEncode (times j)) (show p.val + 1 < 4 by omega)]
    fin_cases p
    · exact hn j 0 1 rfl
    · exact hn j 1 2 rfl
    · rfl
  have inj : Function.Injective r := by
    intro j k he
    apply hinj 0
    rw [← start j 0, ← start k 0, he]
  refine ⟨((List.ofFn r).map delimit).flatten, length_bound hx times (fun _ => rfl) ?_,
    (check_iff hx _).mpr ⟨rfl, hd, List.length_ofFn, ?_, List.nodup_ofFn.mpr inj, ?_⟩⟩
  · intro j t ht
    have hs (p : Fin 3) : σ p j ≤ D := (Nat.le_add_right _ _).trans (hend p j)
    simp only [times, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact hs 0
    · exact hs 1
    · exact hs 2
    · exact hend 2 j
  · intro i hi hr
    rw [List.getElem_ofFn]
    let j : Fin jobs.length := ⟨i, hi⟩
    refine ⟨hlen _ (List.getElem_mem hi), ?_, fun p => ?_⟩
    · change frameCountEq (encodeNat 4) (bitEncode (times j)) = true
      rw [frameCountEq_decode (bitDecode_bitEncode _), decode_encodeNat]
      exact decide_eq_true rfl
    · change fieldNat (r j) p + taskLength (3, jobs, D) p j = fieldNat (r j) (p.val + 1) ∧
        fieldNat (r j) (p.val + 1) ≤ D
      rw [start, finish]
      exact ⟨rfl, hend p j⟩
  · intro a ha b hb
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hb
    by_cases h : j = k
    · rw [compatible, Bool.or_eq_true, sameRow_iff]
      exact .inl (congrArg r h)
    apply (compatible_iff (inj.ne h)).mpr
    intro p
    rw [start, start, finish]
    exact ⟨(hinj p).ne h, hsep p k j⟩

/-- **THREE-PROCESSOR NO-WAIT FLOW-SHOP SCHEDULING belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem threeProcessorNoWaitFlowShop_mem_NP :
    threeProcessorNoWaitFlowShopDec ∈ Cslib.Complexity.NP := by
  open Polynomial in
    refine ⟨X * (C 2 * (C 4 * (C 2 * (X + 1) + 1)) + 1), verify, polyVerify, ?_⟩
  intro x
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one, verify, threeProcessorNoWaitFlowShopDec]
  cases hx : bitDecode (α := NoWaitFlowShopSchedulingInstance) x with
  | none => simp
  | some i =>
    obtain ⟨m, jobs, D⟩ := i
    simp only [decide_eq_true_eq, Option.isSome_some, Bool.true_and]
    exact ⟨fun h => complete hx h.1 h.2, fun ⟨_, _, hc⟩ => sound hx hc⟩

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorNoWaitFlowShop
