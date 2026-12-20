/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesTotalTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import Mathlib.Algebra.BigOperators.Fin

/-!
# Three-machine robot flow shop with total tardiness belongs to NP

A certificate lists five starts and a cumulative budget per job. The verifier checks that each
budget increment covers the job's tardiness, using only addition and comparison. It generates
indices from the input, so even identical jobs with zero tardiness must use distinct machine
slots. Unit weights bound each completion time by the due date plus the instance bound, without
any need to compress idle periods.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesTotalTardiness

open RobotFlowShopThreeMachinesWeightedTardiness
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan FrameMap
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Input := RobotFlowShopThreeMachinesWeightedTardinessInstance
local notation "Bits" => List Bool
local notation "Data" => ℕ × ℕ × ℕ × ℕ

private structure Record where
  a : ℕ
  b : ℕ
  c : ℕ
  e : ℕ
  f : ℕ
  budget : ℕ

private def readData (p : Bits) : Data :=
  (decodeNat (firstFrame p), decodeNat (firstFrame (afterFrame p)),
    decodeNat (firstFrame (afterFrame (afterFrame p))),
    decodeNat (afterFrame (afterFrame (afterFrame p))))

private def unpack (p : Bits) : Record :=
  let q := afterFrame (afterFrame p)
  let d := readData q
  ⟨decodeNat (firstFrame p), decodeNat (firstFrame (afterFrame p)), d.1, d.2.1, d.2.2.1, d.2.2.2⟩

private def pack (r : Record) : Bits :=
  delimit (encodeNat r.a) ++ (delimit (encodeNat r.b) ++ (delimit (encodeNat r.c) ++
    (delimit (encodeNat r.e) ++ (delimit (encodeNat r.f) ++ encodeNat r.budget))))

/-- Position zero is reserved for an initial budget. Every bit string determines starts and
budgets, even if the defaults for missing frames are used. -/
private def entry (w : Bits) (n : ℕ) : Record := unpack (frameAt (encodeNat n) w)

private def fits (d : Data) (K prior : ℕ) (r : Record) : Bool :=
  decide (d.2.2.2 = 1) && decide (r.a < r.b) && !decide (r.c < r.b + d.1) &&
    decide (r.c < r.e) && !decide (r.f < r.e + d.2.1) && !decide (K < r.budget) &&
    !decide (r.budget < prior) && decide (prior + r.f < r.budget + d.2.2.1)

private def apart (b t e u : ℕ) : Bool :=
  decide (t = 0) || decide (u = 0) || !decide (e < b + t) || !decide (b < e + u)

private def compatible (j k : ℕ) (d g : Data) (r s : Record) : Bool :=
  apart r.b d.1 s.e g.2.1 && (decide (j = k) ||
    (!decide (r.a = s.a) && !decide (r.c = s.c) && !decide (r.f = s.f) &&
      apart r.b d.1 s.b g.1 && apart r.e d.2.1 s.e g.2.1))

private def indices (x : Bits) : Bits :=
  (((List.range (frameMarks (firstFrame x)).length).map encodeNat).map delimit).flatten

private def inspectPair (ctx k : Bits) : Bool :=
  let j := firstFrame ctx
  let jobs := firstFrame (firstFrame (afterFrame ctx))
  let w := afterFrame (afterFrame ctx)
  compatible (decodeNat j) (decodeNat k) (readData (frameAt j jobs)) (readData (frameAt k jobs))
    (entry w (decodeNat j + 1)) (entry w (decodeNat k + 1))

private def inspectJob (ctx j : Bits) : Bool :=
  let x := firstFrame ctx
  let w := afterFrame ctx
  fits (readData (frameAt j (firstFrame x))) (decodeNat (afterFrame x))
      (entry w (decodeNat j)).budget (entry w (decodeNat j + 1)) &&
    allF inspectPair (delimit j ++ ctx) (indices x)

private def checkSchedule (p : Bits × Bits) : Bool :=
  (bitDecode (α := Input) p.1).isSome &&
    allF inspectJob (delimit p.1 ++ p.2) (indices p.1)

/-! ### Polynomial running time -/

private theorem polyIndicesOf {x : Bits → Bits} (hx : IsPolyTime x) :
    IsPolyTime fun s => indices (x s) := by
  have hm : IsPolyTime frameMarks := polyScan _ _ _
  have h := polyTabulate ((hx.comp polyFirstFrame).comp hm) (polyConst [])
    (f := fun u _ => delimit (encodeNat u.length))
    (polyFirstFrame.comp CardinalitySubsetSum.polyFramedLength)
  simpa only [indices, Function.comp_def, List.length_replicate, List.map_map,
    List.flatMap_def] using h

private theorem polyApart {b t e u : Bits → Bits} (hb : IsPolyTime b) (ht : IsPolyTime t)
    (he : IsPolyTime e) (hu : IsPolyTime u) : IsPolyTime fun s =>
      apart (decodeNat (b s)) (decodeNat (t s)) (decodeNat (e s)) (decodeNat (u s)) := by
  have zero := polyConst (encodeNat 0)
  simpa only [apart, decode_encodeNat] using combine Bool.or (combine Bool.or (combine Bool.or
    (polyNatEq ht zero) (polyNatEq hu zero)) (polyNotB (polyNatLt he (polyEncodeAdd hb ht))))
    (polyNotB (polyNatLt hb (polyEncodeAdd he hu)))

private theorem polyEntryBits {w j : Bits → Bits} (hw : IsPolyTime w) (hj : IsPolyTime j)
    (n : ℕ) : IsPolyTime fun s => frameAt (encodeNat (decodeNat (j s) + n)) (w s) := by
  simpa only [decode_encodeNat] using polyFrameAt (polyEncodeAdd hj (polyConst (encodeNat n))) hw

private theorem polyInspectPair :
    IsPolyTime fun s => inspectPair (firstFrame s) (afterFrame s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have j := F.comp F
  have k := A
  have ctx := F.comp A
  have jobs := (ctx.comp F).comp F
  have d := polyFrameAt j jobs
  have g := polyFrameAt k jobs
  have r := polyEntryBits (ctx.comp A) j 1
  have s := polyEntryBits (ctx.comp A) k 1
  have b := r.comp A
  have b' := s.comp A
  have c := b.comp A
  have c' := b'.comp A
  have e := c.comp A
  have e' := c'.comp A
  exact combine Bool.and
    (polyApart (b.comp F) (d.comp F) (e'.comp F) ((g.comp A).comp F))
    (combine Bool.or (polyNatEq j k) (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and (polyNotB (polyNatEq (r.comp F) (s.comp F)))
        (polyNotB (polyNatEq (c.comp F) (c'.comp F))))
      (polyNotB (polyNatEq ((e.comp A).comp F) ((e'.comp A).comp F))))
      (polyApart (b.comp F) (d.comp F) (b'.comp F) (g.comp F)))
      (polyApart (e.comp F) ((d.comp A).comp F) (e'.comp F) ((g.comp A).comp F))))

private theorem polyInspectJob : IsPolyTime fun s => inspectJob (firstFrame s) (afterFrame s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have x := F.comp F
  have w := F.comp A
  have d := polyFrameAt A (x.comp F)
  have due := (d.comp A).comp A
  have r := polyEntryBits w A 1
  have b := r.comp A
  have c := b.comp A
  have e := c.comp A
  have f := e.comp A
  have total := f.comp A
  have prev := polyEntryBits w A 0
  have p := ((((prev.comp A).comp A).comp A).comp A).comp A
  refine combine Bool.and ?_ (polyAllF (P := inspectPair) polyInspectPair (polyPack A F)
    (polyIndicesOf x))
  have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatEq (due.comp A) (polyConst (encodeNat 1))) (polyNatLt (r.comp F) (b.comp F)))
      (polyNotB (polyNatLt (c.comp F) (polyEncodeAdd (b.comp F) (d.comp F)))))
      (polyNatLt (c.comp F) (e.comp F)))
      (polyNotB (polyNatLt (f.comp F) (polyEncodeAdd (e.comp F) ((d.comp A).comp F)))))
      (polyNotB (polyNatLt (x.comp A) total))) (polyNotB (polyNatLt total p)))
      (polyNatLt (polyEncodeAdd p (f.comp F)) (polyEncodeAdd total (due.comp F)))
  simp only [decode_encodeNat, Nat.add_zero] at h
  exact h

private theorem polyVerify : IsPolyTime checkSchedule := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp hu
  have w := polyAfterFrame.comp hu
  have n := polyDecodable_nat
  have dec : PolyDecodable Input := polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod n (polyDecodable_prod n (polyDecodable_prod n n)))) n
  refine polyFromRaw (combine Bool.and (dec _ x) (polyAllF (P := inspectJob) polyInspectJob
    (polyPack x w) (polyIndicesOf x))) ?_
  rintro ⟨u, v⟩
  simp only [Function.comp_apply, show bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v
    from rfl, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, checkSchedule]

/-! ### Interpreting the verifier on an arbitrary decoding -/

private theorem data_eq {p : Bits} {d : Data} (h : bitDecode p = some d) : readData p = d := by
  obtain ⟨h₁, h'⟩ := decode_pair_fields h
  obtain ⟨h₂, h''⟩ := decode_pair_fields h'
  obtain ⟨h₃, h₄⟩ := decode_pair_fields h''
  exact Prod.ext (Option.some.inj h₁) (Prod.ext (Option.some.inj h₂)
    (Prod.ext (Option.some.inj h₃) (Option.some.inj h₄)))

private theorem all_indices {x : Bits} {i : Input} (hx : bitDecode x = some i)
    (P : Bits → Bits → Bool) (c : Bits) :
    allF P c (indices x) = true ↔ ∀ j : Job i, P c (encodeNat j) = true := by
  obtain ⟨bs, hb, hd⟩ := MinimumEquivalentDigraph.list_frames (decode_pair_fields hx).1
  simp only [indices, hb, frameMarks_frames, List.length_replicate, hd.length_eq,
    allF, undelimitBlocks_flatten_delimit, List.all_eq_true, List.mem_map, List.mem_range,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Fin.forall_iff]

private def Valid (i : Input) (w : Bits) : Prop :=
  ∀ j : Job i, fits (i.1.get j) i.2 (entry w j).budget (entry w (j.val + 1)) = true ∧
    ∀ k : Job i, compatible j k (i.1.get j) (i.1.get k)
      (entry w (j.val + 1)) (entry w (k.val + 1)) = true

private theorem checkSchedule_iff {x : Bits} {i : Input} (hx : bitDecode x = some i) (w : Bits) :
    checkSchedule (x, w) = true ↔ Valid i w := by
  obtain ⟨hl, hk⟩ := decode_pair_fields hx
  have hK : decodeNat (afterFrame x) = i.2 := Option.some.inj hk
  have hd (j : Job i) : readData (frameAt (encodeNat j) (firstFrame x)) = i.1.get j := by
    have h := frameAt_decode hl (j := encodeNat j) (by simp)
    simpa using data_eq h
  simp only [checkSchedule, hx, Option.isSome_some, Bool.true_and, all_indices hx, inspectJob,
    firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true, inspectPair, decode_encodeNat,
    hK, hd, Valid]

private theorem apart_iff (b t e u : ℕ) : apart b t e u = true ↔
    Disjoint (Finset.Ico b (b + t)) (Finset.Ico e (e + u)) := by
  rw [← Finset.disjoint_coe, Finset.coe_Ico, Finset.coe_Ico, Set.Ico_disjoint_Ico,
    min_le_iff, le_max_iff, le_max_iff]
  simp only [apart, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  omega

private theorem fits_iff (d : Data) (K prior : ℕ) (r : Record) : fits d K prior r = true ↔
    d.2.2.2 = 1 ∧ (r.a + 1 ≤ r.b ∧ r.b + d.1 ≤ r.c ∧ r.c + 1 ≤ r.e ∧ r.e + d.2.1 ≤ r.f) ∧
      r.budget ≤ K ∧ prior + (r.f + 1 - d.2.2.1) ≤ r.budget := by
  simp only [fits, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  omega

private theorem compatible_iff (j k : ℕ) (d g : Data) (r s : Record) :
    compatible j k d g r s = true ↔
      Disjoint (Finset.Ico r.b (r.b + d.1)) (Finset.Ico s.e (s.e + g.2.1)) ∧
      (j ≠ k → r.a ≠ s.a ∧ r.c ≠ s.c ∧ r.f ≠ s.f ∧
        Disjoint (Finset.Ico r.b (r.b + d.1)) (Finset.Ico s.b (s.b + g.1)) ∧
        Disjoint (Finset.Ico r.e (r.e + d.2.1)) (Finset.Ico s.e (s.e + g.2.1))) := by
  by_cases h : j = k <;> simp [compatible, apart_iff, h, and_assoc]

/-- The budgets telescope; even a nonzero initial budget cannot lower the charge. -/
private theorem charge_le {n K : ℕ} (p : ℕ → ℕ) (t : Fin n → ℕ)
    (h : ∀ j : Fin n, p (j.val + 1) ≤ K ∧ p j + t j ≤ p (j.val + 1)) :
    ∑ j, t j ≤ K := by
  by_cases hz : n = 0
  · subst n; simp
  have hn := (h ⟨n - 1, by omega⟩).1
  simp only [Nat.sub_add_cancel (show 1 ≤ n by omega)] at hn
  have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ => (h j).2
  rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range p,
    Fin.sum_univ_eq_sum_range (fun k => p (k + 1))] at hs
  have he := (Finset.sum_range_succ p n).symm.trans (Finset.sum_range_succ' p n)
  omega

private theorem sound {i : Input} {w : Bits} (h : Valid i w) :
    WellFormed i ∧ RobotFlowShopThreeMachinesWeightedTardinessFeasible i := by
  let r (j : Job i) := entry w (j.val + 1)
  have hf (j : Job i) := (fits_iff _ _ _ _).mp (h j).1
  have hp (j k : Job i) := (compatible_iff _ _ _ _ _ _).mp ((h j).2 k)
  have sep (j k : Job i) (hne : j ≠ k) := (hp j k).2 (Fin.val_ne_of_ne hne)
  refine ⟨?_, fun j => (r j).a, fun j => (r j).b, fun j => (r j).c, fun j => (r j).e,
    fun j => (r j).f, ⟨fun j => (hf j).2.1, ?_, ?_, ?_, ?_, ?_, fun j k => (hp j k).1⟩, ?_⟩
  · intro d hd
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hd
    exact (hf j).1
  · exact fun j k he => by_contra fun hne => (sep j k hne).1 he
  · exact fun j k he => by_contra fun hne => (sep j k hne).2.1 he
  · exact fun j k he => by_contra fun hne => (sep j k hne).2.2.1 he
  · exact fun j k hne => (sep j k hne).2.2.2.1
  · exact fun j k hne => (sep j k hne).2.2.2.2
  · apply charge_le (fun n => (entry w n).budget)
    intro j
    rw [(hf j).1, one_mul]
    exact (hf j).2.2

/-! ### Constructing a short certificate -/

private def certificate {n : ℕ} (r : Fin n → Record) : Bits :=
  (([] :: List.ofFn (fun j => pack (r j))).map delimit).flatten

private theorem entry_certificate {n : ℕ} (r : Fin n → Record) (j : Fin n) :
    entry (certificate r) (j.val + 1) = r j := by
  simp only [entry, certificate, frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat]
  simp [List.getD, unpack, readData, pack]

private theorem certificate_exists {i : Input} (hw : WellFormed i)
    (h : RobotFlowShopThreeMachinesWeightedTardinessFeasible i) :
    ∃ r : Job i → Record, Valid i (certificate r) := by
  obtain ⟨a, b, c, e, f, ⟨ho, ha, hc, hf, hb, he, hbe⟩, ht⟩ := h
  have unit (j : Job i) : (i.1.get j).2.2.2 = 1 := hw _ (List.get_mem _ _)
  let t (k : ℕ) := if hk : k < i.1.length then f ⟨k, hk⟩ + 1 - i.1[k].2.2.1 else 0
  let p (k : ℕ) := ∑ l ∈ Finset.range k, t l
  have step (j : Job i) : p (j.val + 1) = p j + (f j + 1 - (i.1.get j).2.2.1) := by
    simp [p, Finset.sum_range_succ, t]
  have limit : p i.1.length ≤ i.2 := by
    unfold p
    rw [← Fin.sum_univ_eq_sum_range t]
    simp only [unit, one_mul] at ht
    simpa [t] using ht
  let r (j : Job i) : Record := ⟨a j, b j, c j, e j, f j, p (j.val + 1)⟩
  have prev (j : Job i) : (entry (certificate r) j).budget = p j := by
    obtain ⟨_ | k, hk⟩ := j
    · simp only [p, Finset.range_zero, Finset.sum_empty, entry, certificate,
        frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat]
      rfl
    · rw [entry_certificate r ⟨k, by omega⟩]
  refine ⟨r, fun j => ?_⟩
  rw [entry_certificate, prev, fits_iff]
  refine ⟨⟨unit j, ho j, (Finset.sum_le_sum_of_subset (Finset.range_mono j.isLt)).trans limit,
    (step j).ge⟩, ?_⟩
  intro k
  rw [entry_certificate, compatible_iff]
  refine ⟨hbe j k, fun hne => ?_⟩
  have ne : j ≠ k := fun h => hne (congrArg Fin.val h)
  exact ⟨ha.ne ne, hc.ne ne, hf.ne ne, hb j k ne, he j k ne⟩

private theorem time_size {x : Bits} {i : Input} (hx : bitDecode x = some i) (j : Job i) :
    (i.2 + (i.1.get j).2.2.1).size ≤ x.length + 2 := by
  obtain ⟨hj, hk⟩ := decode_pair_fields hx
  have hK : decodeNat (afterFrame x) = i.2 := Option.some.inj hk
  have bound : i.2.size ≤ x.length + 1 := by
    rw [← hK]
    exact (MinimumEquivalentDigraph.size_decodeNat_le _).trans
      (Nat.succ_le_succ (length_afterFrame_le _))
  have hd (p : Bits) (d : Data) (hp : bitDecode p = some d) : d.2.2.1.size ≤ p.length := by
    obtain ⟨_, q, rfl, -, hq⟩ := decoded_pair_parts hp
    obtain ⟨_, z, rfl, -, hz⟩ := decoded_pair_parts hq
    obtain ⟨u, _, rfl, hu, -⟩ := decoded_pair_parts hz
    have hu' : decodeNat u = d.2.2.1 := Option.some.inj hu
    rw [← hu']
    simp only [List.length_append, length_delimit]
    have := MinimumEquivalentDigraph.size_decodeNat_le u
    omega
  have sum := sum_le_of_decode (fun d : Data => d.2.2.1.size) hd hj
  have due : (i.1.get j).2.2.1.size ≤ x.length + 1 := by
    have := length_frames x
    exact (List.le_sum_of_mem (List.mem_map_of_mem (f := fun d : Data => d.2.2.1.size)
      (List.get_mem _ j))).trans (sum.trans (by omega))
  apply Nat.size_le.mpr
  rw [pow_succ]
  have := Nat.size_le.mp bound
  have := Nat.size_le.mp due
  omega

private theorem length_certificate {x : Bits} {i : Input} (hx : bitDecode x = some i)
    {r : Job i → Record} (hv : Valid i (certificate r)) :
    (certificate r).length ≤ 55 * (x.length + 1) ^ 2 := by
  have short (j : Job i) : (delimit (pack (r j))).length ≤ 55 * (x.length + 1) := by
    have h := (hv j).1
    rw [entry_certificate, fits_iff] at h
    obtain ⟨-, ⟨h₁, h₂, h₃, h₄⟩, hK, hs⟩ := h
    have sz (m : ℕ) (hm : m ≤ i.2 + (i.1.get j).2.2.1) :=
      (Nat.size_le_size hm).trans (time_size hx j)
    have := sz (r j).a (by omega)
    have := sz (r j).b (by omega)
    have := sz (r j).c (by omega)
    have := sz (r j).e (by omega)
    have := sz (r j).f (by omega)
    have := sz (r j).budget (by omega)
    simp only [pack, length_delimit, List.length_append, BinaryNatEncoding.length_encodeNat]
    omega
  rw [certificate, List.length_flatten]
  refine (List.sum_le_length_nsmul _ (55 * (x.length + 1)) ?_).trans ?_
  · intro m hm
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    rcases List.mem_cons.mp hp with h | h
    · subst p
      change 1 ≤ 55 * (x.length + 1)
      omega
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
      exact short j
  · simp only [List.length_map, List.length_cons, List.length_ofFn, smul_eq_mul]
    have := decoded_fst_list_length_le hx
    nlinarith

/-- **ROBOT FLOW SHOP, TOTAL TARDINESS `F3;R1|p_ij=1;t_ik|ΣT_i` belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem robotFlowShopThreeMachinesTotalTardiness_mem_NP :
    robotFlowShopThreeMachinesTotalTardinessDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 55 * (Polynomial.X + 1) ^ 2, checkSchedule, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [robotFlowShopThreeMachinesTotalTardinessDec, hx, checkSchedule]
  | some i =>
    simp only [robotFlowShopThreeMachinesTotalTardinessDec, hx, decide_eq_true_eq,
      checkSchedule_iff hx]
    constructor
    · rintro ⟨hw, h⟩
      obtain ⟨r, hv⟩ := certificate_exists hw h
      exact ⟨certificate r, by simpa using length_certificate hx hv, hv⟩
    · rintro ⟨w, -, hv⟩
      exact sound hv

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesTotalTardiness
