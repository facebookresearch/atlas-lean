/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SchedulingWithIndividualDeadlinesDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingSatDecPolyManyOneRedPrecedenceConstrainedScheduling
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to SCHEDULING WITH INDIVIDUAL DEADLINES

`satDec_polyManyOneRed_schedulingWithIndividualDeadlines`: a polynomial-time many-one reduction
from SAT to SCHEDULING WITH INDIVIDUAL DEADLINES.

This reduction is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SchedulingWithIndividualDeadlines

open BitstringEncoding ComplexityTheory
open Computability (encodeNat decodeNat)
open PrecedenceConstrainedScheduling
  (PrecedenceConstrainedSchedulingInstance PrecedenceConstrainedSchedulingFeasible
    precedenceConstrainedSchedulingDec)

/-! ### The instance map -/

-- A PRECEDENCE CONSTRAINED SCHEDULING instance `(l, m, <, D)` becomes the instance with the same
-- processors and precedence pairs in which a task of length `1` gets the deadline `D` and any
-- other task the deadline `0`. A task of another length thus makes the image malformed, as it
-- makes the source malformed. For `D = 0` the image gets `0` processors, so that it is malformed
-- even when there are no tasks.
private def toDeadlines (i : PrecedenceConstrainedSchedulingInstance) :
    SchedulingWithIndividualDeadlinesInstance :=
  (if i.2.2.2 = 0 then 0 else i.2.1, i.2.2.1, i.1.map fun l => if l = 1 then i.2.2.2 else 0)

-- Strict orders and schedules on `Fin n` given by the same pairs and deadlines do not depend on
-- how `n` is written.
private theorem strictOrder_congr {n n' : ℕ} (h : n = n') (P : List (ℕ × ℕ)) :
    IsStrictOrder (Fin n) (fun t t' => ((t : ℕ), (t' : ℕ)) ∈ P) ↔
      IsStrictOrder (Fin n') (fun t t' => ((t : ℕ), (t' : ℕ)) ∈ P) := by
  subst h
  rfl

private theorem feasible_congr {n n' : ℕ} (h : n = n') (m D : ℕ) (P : List (ℕ × ℕ))
    (d : Fin n' → ℕ) (hd : ∀ t, d t = D) :
    (∃ σ : Fin n → ℕ, (∀ u, (Finset.univ.filter fun t => σ t ≤ u ∧ u < σ t + 1).card ≤ m) ∧
        (∀ t, σ t + 1 ≤ D) ∧ ∀ t t' : Fin n, ((t : ℕ), (t' : ℕ)) ∈ P → σ t + 1 ≤ σ t') ↔
      ∃ σ : Fin n' → ℕ, (∀ u, (Finset.univ.filter fun t => σ t ≤ u ∧ u < σ t + 1).card ≤ m) ∧
        (∀ t t' : Fin n', ((t : ℕ), (t' : ℕ)) ∈ P → σ t + 1 ≤ σ t') ∧ ∀ t, σ t + 1 ≤ d t := by
  subst h
  simp only [hd]
  exact ⟨fun ⟨σ, h1, h2, h3⟩ => ⟨σ, h1, h3, h2⟩, fun ⟨σ, h1, h3, h2⟩ => ⟨σ, h1, h2, h3⟩⟩

-- With unit lengths and `D > 0`, the two instances have the same processors, the same
-- precedence relation on the same tasks, and the deadline `D` for every task, so the running
-- sets, the precedence conditions and the deadline conditions coincide.
private theorem toDeadlines_iff (i : PrecedenceConstrainedSchedulingInstance) :
    (PrecedenceConstrainedScheduling.WellFormed i ∧ PrecedenceConstrainedSchedulingFeasible i) ↔
      (WellFormed (toDeadlines i) ∧ SchedulingWithIndividualDeadlinesFeasible (toDeadlines i)) := by
  obtain ⟨L, m, P, D⟩ := i
  by_cases hD : D = 0
  · subst hD
    constructor
    · rintro ⟨⟨-, -, -, -, h⟩, -⟩
      exact absurd h (lt_irrefl 0)
    · rintro ⟨⟨h, -⟩, -⟩
      simp [toDeadlines] at h
  by_cases hL : ∀ l ∈ L, l = 1
  · have hlen : (L.map fun l => if l = 1 then D else 0).length = L.length := List.length_map _
    have hd (t : Fin (L.map fun l => if l = 1 then D else 0).length) :
        deadline (toDeadlines (L, m, P, D)) t = D := by
      simp only [deadline, toDeadlines]
      rw [List.getD_eq_getElem _ _ t.2, List.getElem_map]
      simp [hL _ (List.getElem_mem _)]
    have hone (t : Fin L.length) :
        PrecedenceConstrainedScheduling.taskLength (L, m, P, D) t = 1 :=
      hL _ (List.get_mem _ _)
    have hm : (toDeadlines (L, m, P, D)).1 = m := by simp [toDeadlines, hD]
    have key := feasible_congr hlen.symm m D P (deadline (toDeadlines (L, m, P, D))) hd
    constructor
    · rintro ⟨⟨-, hm0, hP, hso, -⟩, hf⟩
      refine ⟨⟨by rw [hm]; exact hm0, fun p hp => ?_, (strictOrder_congr hlen.symm P).mp hso, ?_⟩,
        ?_⟩
      · rw [show (toDeadlines (L, m, P, D)).2.2.length = L.length from hlen]
        exact hP p hp
      · intro d hdm
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hdm
        simp only [hL l hl, ite_true]
        omega
      · simp only [PrecedenceConstrainedSchedulingFeasible, PrecedenceConstrainedScheduling.running,
          hone] at hf
        unfold SchedulingWithIndividualDeadlinesFeasible
        rw [hm]
        exact key.mp hf
    · rintro ⟨⟨hm0, hP, hso, -⟩, hf⟩
      refine ⟨⟨hL, by rw [← hm]; exact hm0, fun p hp => ?_, (strictOrder_congr hlen.symm P).mpr hso,
        Nat.pos_of_ne_zero hD⟩, ?_⟩
      · rw [← hlen]
        exact hP p hp
      · unfold SchedulingWithIndividualDeadlinesFeasible at hf
        rw [hm] at hf
        simp only [PrecedenceConstrainedSchedulingFeasible, PrecedenceConstrainedScheduling.running,
          hone]
        exact key.mpr hf
  · push Not at hL
    obtain ⟨l, hl, hl1⟩ := hL
    have h0 : (0 : ℕ) ∈ (toDeadlines (L, m, P, D)).2.2 := List.mem_map.mpr ⟨l, hl, by simp [hl1]⟩
    constructor
    · rintro ⟨⟨h, -⟩, -⟩
      exact absurd (h l hl) hl1
    · rintro ⟨⟨-, -, -, h⟩, -⟩
      exact absurd (h 0 h0) (lt_irrefl 0)

/-! ### The map on bit strings -/

open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

-- The fields of an encoded source instance: the lengths, `m`, the pairs and `D`.
private def lensBits (y : List Bool) : List Bool := firstFrame y

private def procBits (y : List Bool) : List Bool := firstFrame (afterFrame y)

private def pairBits (y : List Bool) : List Bool := firstFrame (afterFrame (afterFrame y))

private def dueBits (y : List Bool) : List Bool := afterFrame (afterFrame (afterFrame y))

-- One deadline frame per length frame, read by index. Numbers are tested after decoding, so a
-- binary form with high zero bits is read as the decoder reads it.
private def deadlineBits (y : List Bool) : List Bool :=
  (List.range (lensBits y).length).flatMap fun i =>
    if frameLt (encodeNat i) (lensBits y) then
      delimit (if decodeNat (frameAt (encodeNat i) (lensBits y)) = decodeNat (encodeNat 1) then
        dueBits y else [])
    else []

private def writeDeadlines (y : List Bool) : List Bool :=
  delimit (if decodeNat (dueBits y) = decodeNat (encodeNat 0) then [] else procBits y) ++
    (delimit (pairBits y) ++ deadlineBits y)

private def ss9ToSs11 (y : List Bool) : List Bool :=
  if (bitDecode (α := PrecedenceConstrainedSchedulingInstance) y).isSome then writeDeadlines y
  else []

private theorem decode_pair_delimit {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {p r : List Bool} {a : α} {b : β} (hp : bitDecode (α := α) p = some a)
    (hr : bitDecode (α := β) r = some b) :
    bitDecode (α := α × β) (delimit p ++ r) = some (a, b) := by
  change (match undelimit (delimit p ++ r) with
    | none => none
    | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  rw [undelimit_delimit]
  simp only [hp, hr]

private theorem decode_nat (b : List Bool) : bitDecode (α := ℕ) b = some (decodeNat b) := rfl

private theorem length_of_blocks :
    ∀ (fuel : ℕ) (x : List Bool) (bs : List (List Bool)), undelimitBlocksAux fuel x = some bs →
      bs.length ≤ fuel
  | _, [], bs, h => by
    simp only [undelimitBlocksAux, Option.some.injEq] at h
    subst h
    simp
  | 0, _ :: _, _, h => by simp [undelimitBlocksAux] at h
  | fuel + 1, b :: x, bs, h => by
    simp only [undelimitBlocksAux, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨pr, -, bs', hbs', rfl⟩ := h
    simpa using length_of_blocks fuel pr.2 bs' hbs'

private theorem deadlineBits_spec (y : List Bool) {bs : List (List Bool)}
    (hb : undelimitBlocks (lensBits y) = some bs) :
    deadlineBits y = (bs.map fun b =>
      delimit (if decodeNat b = 1 then dueBits y else [])).flatten := by
  have hn : bs.length ≤ (lensBits y).length := length_of_blocks _ _ _ hb
  unfold deadlineBits
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hn
  rw [hr, List.range_add, List.flatMap_append]
  have htail : ((List.range r).map (bs.length + ·)).flatMap (fun i =>
      if frameLt (encodeNat i) (lensBits y) then
        delimit (if decodeNat (frameAt (encodeNat i) (lensBits y)) = decodeNat (encodeNat 1) then
          dueBits y else [])
      else []) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro i hi
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hi
    simp [frameLt, hb, Computability.decode_encodeNat]
  rw [htail, List.append_nil, List.flatMap]
  refine congrArg List.flatten (List.ext_getElem (by simp) fun i h1 h2 => ?_)
  have hi : i < bs.length := by simpa using h1
  simp [frameLt, frameAt, hb, Computability.decode_encodeNat, hi]

private theorem writeDeadlines_spec (y : List Bool) {i : PrecedenceConstrainedSchedulingInstance}
    (h : bitDecode (α := PrecedenceConstrainedSchedulingInstance) y = some i) :
    bitDecode (α := SchedulingWithIndividualDeadlinesInstance) (writeDeadlines y) =
      some (toDeadlines i) := by
  obtain ⟨L, m, P, D⟩ := i
  obtain ⟨pL, r1, rfl, hL, h1⟩ := decoded_pair_parts h
  obtain ⟨pm, r2, rfl, hm, h2⟩ := decoded_pair_parts h1
  obtain ⟨pP, pD, rfl, hP, hD⟩ := decoded_pair_parts h2
  rw [decode_nat, Option.some.injEq] at hm hD
  change (undelimitBlocks pL).bind (List.mapM bitDecode) = some L at hL
  obtain ⟨bs, hbs, hmap⟩ := Option.bind_eq_some_iff.mp hL
  rw [mapM_decode_nat, Option.some.injEq] at hmap
  subst hmap hm hD
  have hlens : lensBits (delimit pL ++ (delimit pm ++ (delimit pP ++ pD))) = pL := by
    simp [lensBits]
  have hdl := deadlineBits_spec (delimit pL ++ (delimit pm ++ (delimit pP ++ pD)))
    (bs := bs) (by rw [hlens]; exact hbs)
  unfold writeDeadlines
  rw [hdl]
  simp only [procBits, pairBits, dueBits, firstFrame_delimit, afterFrame_delimit,
    Computability.decode_encodeNat]
  refine decode_pair_delimit ?_ (decode_pair_delimit hP ?_)
  · have hnil : decodeNat [] = 0 := rfl
    rw [decode_nat]
    split_ifs <;> simp_all
  · change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [show (bs.map fun b => delimit (if decodeNat b = 1 then pD else [])) =
      (bs.map fun b => if decodeNat b = 1 then pD else []).map delimit by simp,
      undelimitBlocks_flatten_delimit]
    simp only [Option.bind_some, mapM_decode_nat, List.map_map]
    congr 1
    apply List.map_congr_left
    intro b _
    simp only [Function.comp_apply]
    split_ifs <;> rfl

private theorem ss9ToSs11_correct (y : List Bool) :
    precedenceConstrainedSchedulingDec y = schedulingWithIndividualDeadlinesDec (ss9ToSs11 y) := by
  classical
  cases h : bitDecode (α := PrecedenceConstrainedSchedulingInstance) y with
  | none =>
    simp only [precedenceConstrainedSchedulingDec, h, ss9ToSs11, Option.isSome_none,
      Bool.false_eq_true, ite_false]
    rfl
  | some i =>
    simp only [precedenceConstrainedSchedulingDec, h, ss9ToSs11, Option.isSome_some, ite_true,
      schedulingWithIndividualDeadlinesDec, writeDeadlines_spec y h]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, toDeadlines_iff]

private theorem polySs9ToSs11 : IsPolyTime ss9ToSs11 := by
  have hid : IsPolyTime fun x : List Bool => x := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have valid := polyDecodable_prod (polyDecodable_list polyDecodable_nat)
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)) (fun x => x) hid
  have hL : IsPolyTime lensBits := polyFirstFrame
  have hm : IsPolyTime procBits := polyAfterFrame.comp polyFirstFrame
  have hP : IsPolyTime pairBits := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have hD : IsPolyTime dueBits := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hidx : IsPolyTime fun s : List Bool => encodeNat (firstFrame s).length := by
    simpa using (PolyCount.length polyFirstFrame).binary
  have hitems := polyAfterFrame.comp hL
  have hat := polyFrameAt hidx hitems
  have hlt := polyFrameLt hidx hitems
  have hone := polyNatEq hat (polyConst (encodeNat 1))
  have hbody := polyIte hlt
    ((polyIte hone (polyAfterFrame.comp hD) (polyConst [])).comp polyDelimit) (polyConst [])
  have hdl : IsPolyTime deadlineBits :=
    polyFlatMapRange (n := fun y => (lensBits y).length) (PolyCount.length hL)
      (by simpa [Function.comp_def] using hbody)
  have hzero := polyNatEq hD (polyConst (encodeNat 0))
  have hproc : IsPolyTime fun y =>
      if decodeNat (dueBits y) = decodeNat (encodeNat 0) then [] else procBits y := by
    simpa using polyIte hzero (polyConst []) hm
  have hwrite : IsPolyTime writeDeadlines := polyPack hproc (polyPack hP hdl)
  exact polyIte valid hwrite (polyConst [])

/-- **SAT reduces to SCHEDULING WITH INDIVIDUAL DEADLINES.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS11]; Brucker, Garey and
Johnson (1977). -/
public theorem satDec_polyManyOneRed_schedulingWithIndividualDeadlines :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec schedulingWithIndividualDeadlinesDec := by
  obtain ⟨f, hf, hfc⟩ :=
    PrecedenceConstrainedScheduling.satDec_polyManyOneRed_precedenceConstrainedScheduling
  exact ⟨fun x => ss9ToSs11 (f x), hf.comp polySs9ToSs11,
    fun x => (hfc x).trans (ss9ToSs11_correct (f x))⟩

end MetaMathlibExt.Complexity.NPComplete.SchedulingWithIndividualDeadlines
