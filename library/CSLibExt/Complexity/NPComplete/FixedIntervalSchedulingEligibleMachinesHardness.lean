/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FixedIntervalSchedulingEligibleMachinesDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.Karp.UnaryGraphFrames
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Choose

/-!
# SAT reduces to fixed-interval scheduling on eligible machines

-/

namespace MetaMathlibExt.Complexity.NPComplete.FixedIntervalSchedulingEligibleMachines

open Cslib.Complexity.Karp
open BitstringEncoding ComplexityTheory Computability

open UnaryGraphFrames (Edges)

private def long (m v : ℕ) : Job := (0, 3 * m + 1, 1, [3 * v, 3 * v + 1, 3 * v + 2])

private def testJob (es : Edges) (i : ℕ) (c : Fin 3) : Job :=
  let e := es.getD i (0, 0)
  let t := 3 * i + c.val + 1
  (t, t + 1, 1, [3 * e.1 + c.val, 3 * e.2 + c.val])

private def jobs (n : ℕ) (es : Edges) : List Job :=
  (List.range n).map (long es.length) ++
    (List.range es.length).flatMap fun i => (List.finRange 3).map (testJob es i)

private def target (n : ℕ) (es : Edges) : FixedIntervalSchedulingEligibleMachinesInstance :=
  (3 * n, jobs n es, (jobs n es).length)

private theorem mem_jobs {n : ℕ} {es : Edges} {a : Job} :
    a ∈ jobs n es ↔ (∃ v < n, long es.length v = a) ∨
      ∃ i < es.length, ∃ c, testJob es i c = a := by
  simp [jobs, List.mem_flatMap]

private theorem jobs_nodup (n : ℕ) (es : Edges) : (jobs n es).Nodup := by
  refine List.nodup_append.mpr ⟨List.nodup_range.map ?_, List.nodup_flatMap.mpr
    ⟨fun i _ => (List.nodup_finRange 3).map ?_, List.nodup_range.imp ?_⟩, ?_⟩
  · intro v w h
    simp only [long, Prod.mk.injEq, List.cons.injEq] at h
    omega
  · intro c d h
    have := congrArg Prod.fst h
    simp only [testJob] at this
    omega
  · intro i j hij a ha hb
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨d, _, he⟩ := List.mem_map.mp hb
    have := congrArg Prod.fst he
    simp only [testJob] at this
    omega
  · intro a ha b hb he
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hb
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hi
    have := congrArg Prod.fst he
    simp [long, testJob] at this

private theorem well_target {n : ℕ} {es : Edges} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    WellFormed (target n es) := by
  intro a ha
  change _ ∧ ∀ k ∈ a.2.2.2, k < 3 * n
  rcases mem_jobs.mp ha with ⟨v, hv, rfl⟩ | ⟨i, hi, c, rfl⟩
  · simp [long]; omega
  · have he := hb _ (List.getElem_mem hi)
    simp [testJob, List.getElem?_eq_getElem hi]; omega

-- With distinct jobs and unit weights we can index the assignment by the job itself.
private theorem full_schedule {m : ℕ} {js : List Job} (hd : js.Nodup)
    (hw : WellFormed (m, js, js.length)) (hu : ∀ a ∈ js, a.2.2.1 = 1) :
    FixedIntervalSchedulingEligibleMachinesFeasible (m, js, js.length) ↔
      ∃ f : Job → ℕ, (∀ a ∈ js, f a ∈ a.2.2.2) ∧
        ∀ a ∈ js, ∀ b ∈ js, a ≠ b → Conflict a b → f a ≠ f b := by
  classical
  constructor
  · rintro ⟨σ, he, hc, hsum⟩
    let s := Finset.univ.filter fun j : Fin js.length => (σ j).isSome
    have hall : s = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.sum_const_nat (m := 1) (fun j _ => hu _ (js.get_mem j)), mul_one] at hsum
      simpa [s] using hsum
    have pick (a : Job) (ha : a ∈ js) : ∃ k : ℕ, ∃ j : Fin js.length, js.get j = a ∧
        ∃ t : Fin m, σ j = some t ∧ t.val = k := by
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
      have hj : j ∈ s := hall ▸ Finset.mem_univ j
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hj).2
      exact ⟨_, j, rfl, t, ht, rfl⟩
    choose! f hf using pick
    refine ⟨f, fun a ha => ?_, fun a ha b hb hab hconf hsame => ?_⟩
    · obtain ⟨j, rfl, t, ht, heq⟩ := hf a ha
      rw [← heq]
      exact he j t ht
    · obtain ⟨j, rfl, t, ht, ht'⟩ := hf a ha
      obtain ⟨l, rfl, u, hu', hu''⟩ := hf b hb
      have : t = u := Fin.ext (ht'.trans (hsame.trans hu''.symm))
      subst u
      exact hc j l (fun h => hab (congrArg js.get h)) t ht hu' hconf
  · rintro ⟨f, he, hc⟩
    let k (j : Fin js.length) : Fin m := ⟨f (js.get j),
      (hw _ (js.get_mem j)).2 _ (he _ (js.get_mem j))⟩
    refine ⟨fun j => some (k j), ?_, ?_, ?_⟩
    · intro j t ht
      cases Option.some.inj ht
      exact he _ (js.get_mem j)
    · intro i j hij t hi hj hconf
      exact hc _ (js.get_mem i) _ (js.get_mem j) (mt hd.get_inj_iff.mp hij) hconf
        (congrArg Fin.val ((Option.some.inj hi).trans (Option.some.inj hj).symm))
    · rw [Finset.sum_const_nat (m := 1) (fun j _ => hu _ (js.get_mem j))]
      simp

private theorem long_mem (m v k : ℕ) : k ∈ (long m v).2.2.2 ↔ ∃ c : Fin 3, k = 3 * v + c.val := by
  simp only [long, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · rintro ⟨c, rfl⟩
    omega

private theorem feasible_iff {n : ℕ} {es : Edges} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    FixedIntervalSchedulingEligibleMachinesFeasible (target n es) ↔ ∃ g, ColProper g es := by
  have unit (a : Job) (ha : a ∈ jobs n es) : a.2.2.1 = 1 := by
    rcases mem_jobs.mp ha with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  rw [target, full_schedule (jobs_nodup n es) (well_target hb) unit]
  constructor
  · rintro ⟨f, he, hc⟩
    have pick (v : ℕ) (hv : v < n) := (long_mem _ _ _).mp
      (he _ (mem_jobs.mpr (.inl ⟨v, hv, rfl⟩)))
    choose! g hg using pick
    refine ⟨g, fun e heq hsame => ?_⟩
    obtain ⟨hu, hv⟩ := hb e heq
    obtain ⟨⟨i, hi⟩, rfl⟩ := List.mem_iff_get.mp heq
    let c := g es[i].1
    have ht : testJob es i c ∈ jobs n es := mem_jobs.mpr (.inr ⟨i, hi, c, rfl⟩)
    have avoid (v : ℕ) (h : v < n) : f (testJob es i c) ≠ 3 * v + (g v).val := by
      rw [← hg v h]
      apply hc _ ht _ (mem_jobs.mpr (.inl ⟨v, h, rfl⟩))
      · exact fun h => by have := congrArg Prod.fst h; simp [testJob, long] at this
      · simp only [Conflict, testJob, long]; omega
    have ha : f (testJob es i c) ∈ [3 * (es.getD i (0, 0)).1 + c.val,
        3 * (es.getD i (0, 0)).2 + c.val] := he _ ht
    simp only [List.getD_eq_getElem _ _ hi, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ha | ha
    · exact avoid _ hu ha
    · apply avoid _ hv
      rw [← hsame]
      exact ha
  · rintro ⟨g, hg⟩
    -- A short job uses a machine not occupied by any long job.
    let free (k : ℕ) := ∀ v, k ≠ 3 * v + (g v).val
    have pick (a : Job) (ha : a ∈ jobs n es) : ∃ k ∈ a.2.2.2,
        (∃ v, a = long es.length v ∧ k = 3 * v + (g v).val) ∨
        (∃ i c, a = testJob es i c ∧ free k) := by
      rcases mem_jobs.mp ha with ⟨v, _, rfl⟩ | ⟨i, hi, c, rfl⟩
      · exact ⟨_, (long_mem _ _ _).mpr ⟨g v, rfl⟩, .inl ⟨v, rfl, rfl⟩⟩
      have avail (v : ℕ) (h : c ≠ g v) : free (3 * v + c.val) := by
        intro w he
        have : v = w := by omega
        subst w
        omega
      have hne := hg _ (List.getElem_mem hi)
      by_cases h : c = g es[i].1
      · exact ⟨3 * es[i].2 + c.val, by simp [testJob, List.getElem?_eq_getElem hi],
          .inr ⟨i, c, rfl, avail _ (h ▸ hne)⟩⟩
      · exact ⟨3 * es[i].1 + c.val, by simp [testJob, List.getElem?_eq_getElem hi],
          .inr ⟨i, c, rfl, avail _ h⟩⟩
    choose! f he hf using pick
    refine ⟨f, he, fun a ha b hb' hne hconf heq => ?_⟩
    rcases hf a ha with ⟨v, rfl, hv⟩ | ⟨i, c, rfl, hi⟩ <;>
      rcases hf b hb' with ⟨w, rfl, hw⟩ | ⟨j, d, rfl, hj⟩
    · exact hne (congrArg (long es.length) (by omega))
    · exact hj v (heq.symm.trans hv)
    · exact hi w (heq.trans hw)
    · simp only [Conflict, testJob] at hconf
      have : i = j := by omega
      have : c = d := by omega
      exact hne (by congr)

/-! ### Concatenating indexed blocks in polynomial time -/

open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polySize)
open CardinalitySubsetSum (polyFramedLength)

-- Feed the generic range iterator a framed unary index and the job-specific data.
private def arg (n : ℕ) (z : Bits) := delimit (List.replicate n false) ++ z

private theorem poly_blocks {f x z : Bits → Bits} (hf : IsPolyTime f)
    (hx : IsPolyTime x) (hz : IsPolyTime z) :
    IsPolyTime fun s => (List.range (x s).length).flatMap fun i => f (arg i (z s)) := by
  have hsize (g : Bits → Bits) (hg : IsPolyTime g) :
      IsPolyTime fun s => List.replicate (g s).length false := by
    simpa [Function.comp_def] using hg.comp (polySize Polynomial.X)
  exact polyFlatMapRange (f := fun s i => f (arg i (z s))) (hsize x hx)
    ((polyPack (hsize _ polyFirstFrame) (polyAfterFrame.comp hz)).comp hf)

/-! ### Parsing the unary graph and emitting binary jobs -/

-- Reuse the unary graph parser: one vertex-count frame, then one frame per edge.
open UnaryGraphFrames (reframe reframe_correct frameStep edgeFrames payload unary)

private def edgeAt (s : Bits) : Bits :=
  frameAt (encodeNat (firstFrame s).length) (afterFrame s)

private theorem edgeAt_arg (es : Edges) (i : ℕ) (hi : i < es.length) :
    edgeAt (arg i (edgeFrames es)) = payload (es.getD i (0, 0)) := by
  simp only [edgeAt, arg, firstFrame_delimit, List.length_replicate, afterFrame_delimit,
    frameAt, edgeFrames, undelimitBlocks_flatten_delimit, decode_encodeNat]
  rw [List.getD_eq_getElem _ _ (by simpa), List.getElem_map, List.getD_eq_getElem _ _ hi]

private def vertexBlock (s : Bits) : Bits :=
  delimit (bitEncode (long (afterFrame s).length (firstFrame s).length))

private def edgeBlock (s : Bits) : Bits :=
  let e := edgeAt s
  let i := (firstFrame s).length
  (List.finRange 3).flatMap fun c =>
    let t := 3 * i + c.val + 1
    delimit (bitEncode ((t, t + 1, 1, [3 * (firstFrame e).length + c.val,
      3 * (afterFrame e).length + c.val]) : Job))

private theorem poly_len {x : Bits → Bits} (hx : IsPolyTime x) :
    IsPolyTime fun s => encodeNat (x s).length := by
  simpa only [Function.comp_def, firstFrame_delimit] using
    (polyAppend (hx.comp polyFramedLength) (polyConst [])).comp polyFirstFrame

private theorem poly_field {x : Bits → Bits} (hx : IsPolyTime x) (c : ℕ) :
    IsPolyTime fun s => delimit (encodeNat (3 * (x s).length + c)) := by
  have h := (polyAppend (polyAppend hx (polyAppend hx hx))
    (polyConst (List.replicate c false))).comp polyFramedLength
  convert h using 2 with s
  simp only [Function.comp_apply, List.length_append, List.length_replicate]
  congr 2; omega

private theorem poly_job {a b : Bits → ℕ} {ms : Bits → List ℕ}
    (ha : IsPolyTime fun s => delimit (encodeNat (a s)))
    (hb : IsPolyTime fun s => delimit (encodeNat (b s)))
    (hm : IsPolyTime fun s => bitEncode (ms s)) :
    IsPolyTime fun s => delimit (bitEncode ((a s, b s, 1, ms s) : Job)) := by
  have pair {α : Type} [BitstringEncoding α] (k : ℕ) (r : α) :
      bitEncode (k, r) = delimit (encodeNat k) ++ bitEncode r := rfl
  simp only [pair]
  exact (polyAppend ha (polyAppend hb (polyAppend (polyConst (delimit (encodeNat 1))) hm))).comp
    polyDelimit

private theorem poly_vertexBlock : IsPolyTime vertexBlock := by
  have h := polyFirstFrame
  unfold vertexBlock long
  refine poly_job (polyConst _) (poly_field polyAfterFrame 1) ?_
  simp only [Cslib.Complexity.DenseSAT.Converter.bitEncode_cons, BinaryNatEncoding.bitEncode_nat]
  exact polyAppend (poly_field h 0) (polyAppend (poly_field h 1)
    (polyAppend (poly_field h 2) (polyConst _)))

private theorem poly_edgeBlock : IsPolyTime edgeBlock := by
  have h : IsPolyTime edgeAt := polyFrameAt (poly_len polyFirstFrame) polyAfterFrame
  have aux (cs : List (Fin 3)) : IsPolyTime fun s => cs.flatMap fun c =>
      let t := 3 * (firstFrame s).length + c.val + 1
      delimit (bitEncode ((t, t + 1, 1, [3 * (firstFrame (edgeAt s)).length + c.val,
        3 * (afterFrame (edgeAt s)).length + c.val]) : Job)) := by
    induction cs with
    | nil => exact polyConst []
    | cons c cs ih =>
      simp only [List.flatMap_cons, Nat.add_assoc]
      refine polyAppend (poly_job (poly_field polyFirstFrame (c.val + 1))
        (poly_field polyFirstFrame (c.val + (1 + 1))) ?_) ih
      simp only [Cslib.Complexity.DenseSAT.Converter.bitEncode_cons,
        BinaryNatEncoding.bitEncode_nat]
      exact polyAppend (poly_field (h.comp polyFirstFrame) c.val)
        (polyAppend (poly_field (h.comp polyAfterFrame) c.val) (polyConst _))
  exact aux _

private def jobBits (s : Bits) : Bits :=
  let es := afterFrame s
  let m := frameMarks es
  ((List.range (firstFrame s).length).flatMap fun i => vertexBlock (arg i m)) ++
    (List.range m.length).flatMap fun i => edgeBlock (arg i es)

private def scheduleBits (x : Bits) : Bits :=
  let s := reframe none x
  let js := jobBits s
  delimit (encodeNat (3 * (firstFrame s).length)) ++
    (delimit js ++ encodeNat (frameMarks js).length)

private theorem poly_scheduleBits : IsPolyTime scheduleBits := by
  have hm : IsPolyTime frameMarks := polyScan _ _ _
  have h := polyAfterFrame.comp hm
  have hj : IsPolyTime jobBits := polyAppend (poly_blocks poly_vertexBlock polyFirstFrame h)
    (poly_blocks poly_edgeBlock h polyAfterFrame)
  exact (polyScan frameStep (fun _ => []) none).comp (polyAppend (poly_field polyFirstFrame 0)
    (polyPack hj (poly_len (hj.comp hm))))

private theorem jobBits_eq (n : ℕ) (es : Edges) :
    jobBits (delimit (List.replicate n true) ++ edgeFrames es) = bitEncode (jobs n es) := by
  have hm : frameMarks (edgeFrames es) = List.replicate es.length true := by
    rw [edgeFrames, frameMarks_frames, List.length_map]
  change _ = (((jobs n es).map bitEncode).map delimit).flatten
  rw [List.map_map, ← List.flatMap_def]
  simp only [jobBits, firstFrame_delimit, afterFrame_delimit, List.length_replicate, hm,
    jobs, List.flatMap_append, List.flatMap_map, List.flatMap_assoc]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · simp [vertexBlock, arg]
  · apply List.flatMap_congr
    intro i hi
    simp only [edgeBlock, edgeAt_arg es i (List.mem_range.mp hi)]
    simp only [payload, unary, arg, firstFrame_delimit, afterFrame_delimit, List.length_replicate,
      Function.comp_def, testJob]

private theorem scheduleBits_eq (n : ℕ) (es : Edges) :
    scheduleBits (encodeE n es) = bitEncode (target n es) := by
  have h : frameMarks (bitEncode (jobs n es)) = List.replicate (jobs n es).length true := by
    change frameMarks (((jobs n es).map bitEncode).map delimit).flatten = _
    rw [frameMarks_frames, List.length_map]
  simp only [scheduleBits, reframe_correct, unary, jobBits_eq, firstFrame_delimit,
    List.length_replicate, h]
  rfl

/-- **SAT reduces to FIXED-INTERVAL SCHEDULING ON ELIGIBLE MACHINES.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Arkin and Silverberg (1987); Hermelin, Itzhaki, Molter, and
Shabtay (2022). -/
public theorem satDec_polyManyOneRed_fixedIntervalSchedulingEligibleMachines :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec fixedIntervalSchedulingEligibleMachinesDec := by
  refine ⟨scheduleBits ∘ reduceCol, isPolyTime_reduceCol.comp poly_scheduleBits, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  apply Bool.eq_iff_iff.mpr
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx, scheduleBits_eq,
    col3Dec_encodeE_eq_true, colorable_iff_exists_colProper hb]
  simp only [fixedIntervalSchedulingEligibleMachinesDec, bitDecode_bitEncode, decide_eq_true_eq,
    well_target hb', feasible_iff hb', true_and]
  exact ⟨And.right, fun h => ⟨hb', h⟩⟩

end MetaMathlibExt.Complexity.NPComplete.FixedIntervalSchedulingEligibleMachines
