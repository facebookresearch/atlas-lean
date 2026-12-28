/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceMakespanDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingSatDecPolyManyOneRedPrecedenceConstrainedScheduling
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import MathlibExt.Computability.TuringMachine.Composition

/-!
# `PMPM|prec; pᵢ = 1|C_max` is NP-hard

This module proves `satDec_polyManyOneRed_multipurposeParallelPrecedenceMakespan`: SAT has a
polynomial-time many-one reduction to multipurpose-machine parallel scheduling with precedence
constraints and unit processing times (`PMPM|prec; pᵢ = 1|C_max`).

The reduction is derived here. For the underlying NP-hardness result: M. R. Garey and
D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*,
W. H. Freeman (1979), problem [SS9] (not read; unverified); J. D. Ullman, Journal of Computer and
System Sciences 10 (1975), 384-393, doi:10.1016/S0022-0000(75)80008-0 (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceMakespan

open BitstringEncoding ComplexityTheory
open MultiPurposeJobShopThreeJobs
  (MPMJobShopInstance Operation opLength eligible IsMPMJobShopSchedule MPMWellFormed)
open UnitFlowShopPrecedenceMakespan (Prec PrecWellFormed)
open PrecedenceConstrainedScheduling (PrecedenceConstrainedSchedulingInstance)
open Computability (encodeNat decodeNat)
open Cslib.Complexity.PolynomialEncoding (PolyRaw.length_le_encode_list)

/-! ### The embedding of PRECEDENCE CONSTRAINED SCHEDULING -/

-- The machines `1, …, m` among `1, …, K`; for `m ≤ K` these are all machines `1, …, m`.
private def machinesUpTo (m K : ℕ) : List ℕ :=
  (List.range K).flatMap fun j => if j < m then [j + 1] else []

-- A PRECEDENCE CONSTRAINED SCHEDULING instance `(l, m, A, D)` becomes the instance with `m`
-- machines, one job of one unit operation per task, eligible on the machines `1, …, m` (listed up
-- to the bound `K = |encoding of l|`, at least the number of tasks), the bound `D`, and the
-- listed pairs `A` as arcs.
private def embed (i : PrecedenceConstrainedSchedulingInstance) :
    MultipurposeParallelPrecedenceMakespanInstance :=
  ((i.2.1, i.1.map (fun _ => [(1, machinesUpTo i.2.1 (bitEncode i.1).length)]), i.2.2.2),
    i.2.2.1)

private theorem mem_machinesUpTo {m K M : ℕ} :
    M ∈ machinesUpTo m K ↔ 1 ≤ M ∧ M ≤ m ∧ M ≤ K := by
  simp only [machinesUpTo, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨j, hj, hM⟩
    split_ifs at hM with h
    · rw [List.mem_singleton] at hM
      omega
    · simp at hM
  · rintro ⟨h1, hm, hK⟩
    refine ⟨M - 1, by omega, ?_⟩
    simp only [show M - 1 < m by omega, ↓reduceIte, List.mem_singleton]
    omega

section Correctness

variable (i : PrecedenceConstrainedSchedulingInstance)

private theorem length_jobs : (embed i).1.2.1.length = i.1.length := by
  simp [embed]

-- The task of an operation, and the operation of a task.
private def toTask (o : Operation (embed i).1) : PrecedenceConstrainedScheduling.Task i :=
  ⟨o.1.1, by rw [← length_jobs i]; exact o.1.2⟩

private def ofTask (t : PrecedenceConstrainedScheduling.Task i) : Operation (embed i).1 :=
  ⟨⟨t.1, by rw [length_jobs i]; exact t.2⟩, ⟨0, by simp [embed]⟩⟩

private theorem toTask_ofTask (t : PrecedenceConstrainedScheduling.Task i) :
    toTask i (ofTask i t) = t := rfl

private theorem toTask_injective : Function.Injective (toTask i) := by
  rintro ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ ⟨⟨j', hj'⟩, ⟨k', hk'⟩⟩ h
  have hjj : j = j' := congrArg Fin.val h
  subst hjj
  have hk1 : k = 0 := by simp [embed] at hk; omega
  have hk1' : k' = 0 := by simp [embed] at hk'; omega
  subst hk1 hk1'
  rfl

private theorem opLength_embed (o : Operation (embed i).1) : opLength (embed i).1 o = 1 := by
  simp [opLength, embed]

private theorem eligible_embed (o : Operation (embed i).1) :
    eligible (embed i).1 o = machinesUpTo i.2.1 (bitEncode i.1).length := by
  simp [eligible, embed]

private theorem prec_embed (o o' : Operation (embed i).1) :
    Prec (embed i).2 o.1 o'.1 ↔ PrecedenceConstrainedScheduling.Prec i (toTask i o) (toTask i o') :=
  Iff.rfl

variable {i}

private theorem taskLength_eq (hw : PrecedenceConstrainedScheduling.WellFormed i)
    (t : PrecedenceConstrainedScheduling.Task i) :
    PrecedenceConstrainedScheduling.taskLength i t = 1 :=
  hw.1 _ (List.get_mem _ _)

private theorem mem_running (hw : PrecedenceConstrainedScheduling.WellFormed i)
    (σ : PrecedenceConstrainedScheduling.Task i → ℕ) (u : ℕ)
    (t : PrecedenceConstrainedScheduling.Task i) :
    t ∈ PrecedenceConstrainedScheduling.running i σ u ↔ σ t = u := by
  simp only [PrecedenceConstrainedScheduling.running, Finset.mem_filter, Finset.mem_univ,
    true_and, taskLength_eq hw]
  omega

private theorem wellFormed_embed (hw : PrecedenceConstrainedScheduling.WellFormed i)
    (hm : i.2.1 ≤ i.1.length) : WellFormed (embed i) := by
  obtain ⟨-, hpos, harcs, hord, -⟩ := hw
  have hK := PolyRaw.length_le_encode_list i.1
  refine ⟨hpos, ⟨rfl, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro job hjob
    simp only [embed, List.mem_map] at hjob
    obtain ⟨_, -, rfl⟩ := hjob
    simp
  · intro job hjob o ho
    simp only [embed, List.mem_map] at hjob
    obtain ⟨_, -, rfl⟩ := hjob
    rw [List.mem_singleton] at ho
    subst ho
    exact List.ne_nil_of_mem (mem_machinesUpTo.2 ⟨le_rfl, hpos, by omega⟩)
  · intro job hjob o ho M hM
    simp only [embed, List.mem_map] at hjob
    obtain ⟨_, -, rfl⟩ := hjob
    rw [List.mem_singleton] at ho
    subst ho
    exact ⟨(mem_machinesUpTo.1 hM).1, (mem_machinesUpTo.1 hM).2.1⟩
  · intro job hjob
    simp only [embed, List.mem_map] at hjob
    obtain ⟨_, -, rfl⟩ := hjob
    simp
  · intro a ha
    rw [length_jobs]
    exact harcs a ha
  · -- The arcs are the strict order of the instance, so a chain of arcs is one arc.
    have : IsTrans (Fin (embed i).1.2.1.length) (Prec (embed i).2) := ⟨fun x y z hxy hyz =>
      hord.toIsTrans.trans (⟨x.1, by rw [← length_jobs i]; exact x.2⟩ :
        PrecedenceConstrainedScheduling.Task i) ⟨y.1, by rw [← length_jobs i]; exact y.2⟩
        ⟨z.1, by rw [← length_jobs i]; exact z.2⟩ hxy hyz⟩
    intro j hj
    rw [Relation.transGen_eq_self] at hj
    have := hord
    exact irrefl_of (PrecedenceConstrainedScheduling.Prec i)
      (⟨j.1, by rw [← length_jobs i]; exact j.2⟩ : PrecedenceConstrainedScheduling.Task i) hj

-- The number of tasks running together with `t` before it, in task order.
private def rank (σ : PrecedenceConstrainedScheduling.Task i → ℕ)
    (t : PrecedenceConstrainedScheduling.Task i) : ℕ :=
  (Finset.univ.filter fun t' => σ t' = σ t ∧ t' < t).card

-- A schedule with at most `m` tasks at a time puts task `t` on machine `rank t + 1 ≤ m`; two
-- tasks at the same time get different ranks.
private theorem feasible_of_feasible (hw : PrecedenceConstrainedScheduling.WellFormed i)
    (hm : i.2.1 ≤ i.1.length)
    (hf : PrecedenceConstrainedScheduling.PrecedenceConstrainedSchedulingFeasible i) :
    MultipurposeParallelPrecedenceMakespanFeasible (embed i) := by
  classical
  obtain ⟨σ, hcap, hD, hprec⟩ := hf
  have hK := PolyRaw.length_le_encode_list i.1
  have hrank (t : PrecedenceConstrainedScheduling.Task i) : rank σ t + 1 ≤ i.2.1 := by
    have hsub : (Finset.univ.filter fun t' => σ t' = σ t ∧ t' < t) ⊆
        (PrecedenceConstrainedScheduling.running i σ (σ t)).erase t := by
      intro t' ht'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht'
      rw [Finset.mem_erase, mem_running hw]
      exact ⟨ne_of_lt ht'.2, ht'.1⟩
    have hmem : t ∈ PrecedenceConstrainedScheduling.running i σ (σ t) :=
      (mem_running hw _ _ _).2 rfl
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hmem] at this
    have := hcap (σ t)
    have := Finset.card_pos.mpr ⟨t, hmem⟩
    unfold rank
    omega
  have hlt {t t' : PrecedenceConstrainedScheduling.Task i} (hσ : σ t = σ t') (h : t < t') :
      rank σ t < rank σ t' := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_of_subset ?_ |>.2 ⟨t, ?_, ?_⟩
    · intro t'' ht''
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht'' ⊢
      exact ⟨ht''.1.trans hσ, ht''.2.trans h⟩
    · simp [hσ, h]
    · simp
  refine ⟨fun o => rank σ (toTask i o) + 1, fun o => σ (toTask i o), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro o
    change rank σ (toTask i o) + 1 ∈ eligible (embed i).1 o
    rw [eligible_embed, mem_machinesUpTo]
    have := hrank (toTask i o)
    omega
  · intro o o' hne ha _ _
    simp only at ha ⊢
    rw [opLength_embed, opLength_embed]
    have hne' : toTask i o ≠ toTask i o' := fun h => hne (toTask_injective i h)
    by_contra hc
    have hσ : σ (toTask i o) = σ (toTask i o') := by omega
    have ha' : rank σ (toTask i o) = rank σ (toTask i o') := by omega
    rcases lt_or_gt_of_ne hne' with h | h
    · exact absurd ha' (ne_of_lt (hlt hσ h))
    · exact absurd ha' (ne_of_gt (hlt hσ.symm h))
  · intro j k k' hk
    have h1 : ((embed i).1.2.1.get j).length = 1 := by
      rw [List.get_eq_getElem]
      simp [embed]
    have := k'.2
    omega
  · intro o o' h
    simp only
    rw [opLength_embed]
    have := hprec _ _ ((prec_embed i o o').1 h)
    rwa [taskLength_eq hw] at this
  · intro o
    simp only
    rw [opLength_embed]
    have := hD (toTask i o)
    rwa [taskLength_eq hw] at this

-- Conversely, the tasks running at one time occupy pairwise different machines among
-- `1, …, m`.
private theorem feasible_of_feasible' (hw : PrecedenceConstrainedScheduling.WellFormed i)
    (hf : MultipurposeParallelPrecedenceMakespanFeasible (embed i)) :
    PrecedenceConstrainedScheduling.PrecedenceConstrainedSchedulingFeasible i := by
  classical
  obtain ⟨a, σ, ⟨hel, hov, -⟩, hprec, hK⟩ := hf
  refine ⟨fun t => σ (ofTask i t), fun u => ?_, fun t => ?_, fun t t' h => ?_⟩
  · have hmaps : ∀ t ∈ PrecedenceConstrainedScheduling.running i (fun t => σ (ofTask i t)) u,
        a (ofTask i t) ∈ Finset.Icc 1 i.2.1 := by
      intro t _
      have := mem_machinesUpTo.1 (by rw [← eligible_embed]; exact hel (ofTask i t))
      simp only [Finset.mem_Icc]
      exact ⟨this.1, this.2.1⟩
    have hinj : Set.InjOn (fun t => a (ofTask i t))
        (PrecedenceConstrainedScheduling.running i (fun t => σ (ofTask i t)) u) := by
      intro t ht t' ht' heq
      by_contra hne
      rw [Finset.mem_coe, mem_running hw] at ht ht'
      have hne' : ofTask i t ≠ ofTask i t' := fun h => hne (by
        rw [← toTask_ofTask i t, ← toTask_ofTask i t', h])
      have := hov _ _ hne' heq (by rw [opLength_embed]; omega) (by rw [opLength_embed]; omega)
      rw [opLength_embed, opLength_embed] at this
      omega
    have := Finset.card_le_card_of_injOn _ hmaps hinj
    simpa using this
  · rw [taskLength_eq hw]
    have := hK (ofTask i t)
    rwa [opLength_embed] at this
  · rw [taskLength_eq hw]
    have := hprec (ofTask i t) (ofTask i t') ((prec_embed i _ _).2 h)
    rwa [opLength_embed] at this

private theorem embed_iff
    (h : i.2.1 = 0 ∨ (PrecedenceConstrainedScheduling.WellFormed i ∧ i.2.1 ≤ i.1.length)) :
    (WellFormed (embed i) ∧ MultipurposeParallelPrecedenceMakespanFeasible (embed i)) ↔
      (PrecedenceConstrainedScheduling.WellFormed i ∧
        PrecedenceConstrainedScheduling.PrecedenceConstrainedSchedulingFeasible i) := by
  rcases h with h0 | ⟨hw, hm⟩
  · constructor
    · rintro ⟨⟨hpos, -⟩, -⟩
      change 0 < i.2.1 at hpos
      omega
    · rintro ⟨⟨-, hpos, -⟩, -⟩
      omega
  · rw [and_iff_right (wellFormed_embed hw hm), and_iff_right hw]
    exact ⟨feasible_of_feasible' hw, feasible_of_feasible hw hm⟩

end Correctness

/-! ### Writing the instance -/

section Writing

open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

-- The input is the encoding of `(l, m, A, D)`: frames holding the encodings of `l`, `m` and `A`,
-- then the bits of `D`.
private def lBits (y : List Bool) : List Bool := firstFrame y
private def mBits (y : List Bool) : List Bool := firstFrame (afterFrame y)
private def aBits (y : List Bool) : List Bool := firstFrame (afterFrame (afterFrame y))
private def dBits (y : List Bool) : List Bool := afterFrame (afterFrame (afterFrame y))

-- The encoding of `machinesUpTo m K` with `K = |lBits y|`.
private def machBits (y : List Bool) : List Bool :=
  (List.range (lBits y).length).flatMap fun j =>
    if j < decodeNat (mBits y) then delimit (encodeNat (j + 1)) else []

-- One frame, the encoding of the job `[(1, machinesUpTo m K)]`, per task.
private def jobsBits (y : List Bool) : List Bool :=
  (List.range (lBits y).length).flatMap fun j =>
    if frameLt (encodeNat j) (lBits y) then
      delimit (delimit (delimit (encodeNat 1) ++ machBits y)) else []

private def writer (y : List Bool) : List Bool :=
  delimit (delimit (mBits y) ++ (delimit (jobsBits y) ++ dBits y)) ++ aBits y

private theorem flatMap_const {α : Type} (l : List α) (X : List Bool) :
    l.flatMap (fun _ => X) = (List.replicate l.length X).flatten := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.replicate_succ, ih]

private theorem flatMap_range_ite (K n : ℕ) (hn : n ≤ K) (X : List Bool) :
    ((List.range K).flatMap fun j => if j < n then X else []) = (List.replicate n X).flatten := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [List.range_add, List.flatMap_append]
  have htail : ((List.range r).map (n + ·)).flatMap
      (fun j => if j < n then X else []) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro j hj
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hj
    simp
  rw [htail, List.append_nil, List.flatMap_congr (g := fun _ => X) (fun j hj => by
    simp [List.mem_range.mp hj]), flatMap_const, List.length_range]

private theorem bitEncode_map_const (ls : List ℕ) (J : List (ℕ × List ℕ)) :
    bitEncode (ls.map fun _ => J) = (List.replicate ls.length (delimit (bitEncode J))).flatten := by
  rw [bitEncode_eq_flatMap, List.flatMap_map, flatMap_const]

private theorem machBits_spec (y : List Bool) :
    machBits y = bitEncode (machinesUpTo (decodeNat (mBits y)) (lBits y).length) := by
  rw [machBits, machinesUpTo, bitEncode_eq_flatMap, List.flatMap_assoc]
  refine List.flatMap_congr fun j _ => ?_
  split_ifs <;> simp

private theorem writer_spec (i : PrecedenceConstrainedSchedulingInstance) :
    writer (bitEncode i) = bitEncode (embed i) := by
  obtain ⟨ls, m, A, D⟩ := i
  have hy : bitEncode ((ls, m, A, D) : PrecedenceConstrainedSchedulingInstance) =
      delimit (bitEncode ls) ++ (delimit (encodeNat m) ++ (delimit (bitEncode A) ++ encodeNat D)) :=
    rfl
  have hl : lBits (bitEncode ((ls, m, A, D) : PrecedenceConstrainedSchedulingInstance)) =
      bitEncode ls := by
    rw [hy, lBits, firstFrame_delimit]
  have hm : mBits (bitEncode ((ls, m, A, D) : PrecedenceConstrainedSchedulingInstance)) =
      encodeNat m := by
    rw [hy, mBits, afterFrame_delimit, firstFrame_delimit]
  have ha : aBits (bitEncode ((ls, m, A, D) : PrecedenceConstrainedSchedulingInstance)) =
      bitEncode A := by
    rw [hy, aBits, afterFrame_delimit, afterFrame_delimit, firstFrame_delimit]
  have hd : dBits (bitEncode ((ls, m, A, D) : PrecedenceConstrainedSchedulingInstance)) =
      encodeNat D := by
    rw [hy, dBits, afterFrame_delimit, afterFrame_delimit, afterFrame_delimit]
  have hjobs : jobsBits (bitEncode ((ls, m, A, D) : PrecedenceConstrainedSchedulingInstance)) =
      bitEncode (ls.map fun _ => [(1, machinesUpTo m (bitEncode ls).length)]) := by
    have hdec : bitDecode (α := List ℕ) (bitEncode ls) = some ls := bitDecode_bitEncode ls
    rw [jobsBits, machBits_spec, hl, hm, Computability.decode_encodeNat]
    simp only [frameLt_decode hdec, Computability.decode_encodeNat, decide_eq_true_eq]
    have hJ : bitEncode [((1 : ℕ), machinesUpTo m (bitEncode ls).length)] =
        delimit (delimit (encodeNat 1) ++ bitEncode (machinesUpTo m (bitEncode ls).length)) := by
      rw [bitEncode_eq_flatMap]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hpair (n : ℕ) (M : List ℕ) : bitEncode (n, M) = delimit (encodeNat n) ++ bitEncode M :=
        rfl
      rw [hpair]
    rw [flatMap_range_ite _ _ (PolyRaw.length_le_encode_list ls), bitEncode_map_const, hJ]
  rw [writer, hm, hjobs, hd, ha]
  rfl

private theorem polyWriter : IsPolyTime writer := by
  have hl : IsPolyTime lBits := polyFirstFrame
  have hm : IsPolyTime mBits := polyAfterFrame.comp polyFirstFrame
  have ha : IsPolyTime aBits := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have hd : IsPolyTime dBits :=
    (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hidx : IsPolyTime fun s : List Bool => encodeNat (firstFrame s).length := by
    simpa using (PolyCount.length polyFirstFrame).binary
  have hcount : PolyCount fun y => (lBits y).length := PolyCount.length hl
  have hmach : IsPolyTime machBits := by
    have hlt := polyNatLt hidx (polyAfterFrame.comp hm)
    have hsucc := hidx.comp polySuccBits
    have hbody : IsPolyTime fun s =>
        if (firstFrame s).length < decodeNat (mBits (afterFrame s)) then
          delimit (encodeNat ((firstFrame s).length + 1)) else [] := by
      have := polyIte hlt (hsucc.comp polyDelimit) (polyConst [])
      simpa [Function.comp_def, Computability.decode_encodeNat, succBits_encodeNat] using this
    exact polyFlatMapRange hcount hbody
  have hjob : IsPolyTime fun y : List Bool =>
      delimit (delimit (delimit (encodeNat 1) ++ machBits y)) := by
    simpa [Function.comp_def] using
      (polyAppend (polyConst (delimit (encodeNat 1))) hmach).comp (polyDelimit.comp polyDelimit)
  have hjobs : IsPolyTime jobsBits := by
    have hlt := polyFrameLt hidx (polyAfterFrame.comp hl)
    have hbody := polyIte hlt (polyAfterFrame.comp hjob) (polyConst [])
    exact polyFlatMapRange hcount (by simpa [Function.comp_def] using hbody)
  exact polyAppend (polyPack hm (polyPack hjobs hd) |>.comp polyDelimit) ha

end Writing

/-- **SAT reduces to `PMPM|prec; pᵢ = 1|C_max`.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS9], and Ullman (1975), via the
case `μᵢ = {M₁, …, M_m}`. -/
public theorem satDec_polyManyOneRed_multipurposeParallelPrecedenceMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multipurposeParallelPrecedenceMakespanDec := by
  classical
  obtain ⟨f, hf, hfx⟩ := PrecedenceConstrainedScheduling.exists_polyManyOneRed_shape
  refine ⟨fun x => writer (f x), hf.comp polyWriter, fun x => ?_⟩
  obtain ⟨hsat, i, hi, hshape⟩ := hfx x
  change Cslib.CookLevin.satDec x = multipurposeParallelPrecedenceMakespanDec (writer (f x))
  rw [hsat, hi, writer_spec]
  simp only [PrecedenceConstrainedScheduling.precedenceConstrainedSchedulingDec,
    multipurposeParallelPrecedenceMakespanDec, bitDecode_bitEncode]
  exact decide_eq_decide.mpr (embed_iff hshape).symm

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceMakespan
