/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SimpleAssemblyLineBalancing
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.NatPair
import CSLibExt.Logics.Propositional.CookReckhowProperties

/-!
# SIMPLE ASSEMBLY LINE BALANCING (SALBP-1) belongs to NP

`simpleAssemblyLineBalancing_mem_NP` states that `simpleAssemblyLineBalancingDec` belongs to
`Cslib.Complexity.NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleAssemblyLineBalancing

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan

/-! ### The certificate and what the verifier checks -/

-- The certificate gives every task a station, a rank that grows along every arc, and a row of
-- times that bounds the load of its station: the station and the rank of every task, a list of
-- the task indices, and for every task `j` a row of times that covers the tasks at the station
-- of `j`.
private abbrev Cert := List ℕ × List ℕ × List ℕ × List (List ℕ)

private abbrev Input := SimpleAssemblyLineBalancingInstance × Cert

-- What the verifier checks: every arc joins two tasks, raises the rank and keeps the station
-- order; the listed indices cover the tasks; every station is below `K`; and the row of every
-- task `j` sums to at most `c` and is at least the time of every task at the station of `j`.
private def Accepts (z : Input) : Prop :=
  (∀ e ∈ z.1.2.1, e.1 < z.1.1.length ∧ e.2 < z.1.1.length ∧
    z.2.2.1.getD e.1 0 < z.2.2.1.getD e.2 0 ∧ z.2.1.getD e.1 0 ≤ z.2.1.getD e.2 0) ∧
  (∀ l ∈ z.2.2.2.1, l < z.1.1.length ∧ z.2.1.getD l 0 < z.1.2.2.2) ∧
  (0 < z.1.1.length → 0 ∈ z.2.2.2.1) ∧
  (∀ l ∈ z.2.2.2.1, l + 1 < z.1.1.length → l + 1 ∈ z.2.2.2.1) ∧
  ∀ j ∈ z.2.2.2.1, (z.2.2.2.2.getD j []).sum ≤ z.1.2.2.1 ∧
    ∀ l ∈ z.2.2.2.1, z.2.1.getD l 0 = z.2.1.getD j 0 →
      z.1.1.getD l 0 ≤ (z.2.2.2.2.getD j []).getD l 0

/-! ### Soundness -/

-- A prefix of a row sums to at most the whole row.
private theorem sum_fin_getD_le (r : List ℕ) (n : ℕ) : ∑ l : Fin n, r.getD l 0 ≤ r.sum := by
  rw [Fin.sum_univ_eq_sum_range (fun l => r.getD l 0)]
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    cases r with
    | nil => simp
    | cons a t =>
      rw [Finset.sum_range_succ']
      simpa [add_comm] using ih t

private theorem sound {i : SimpleAssemblyLineBalancingInstance} {c : Cert} (h : Accepts (i, c)) :
    WellFormed i ∧ SimpleAssemblyLineBalancingFeasible i := by
  obtain ⟨harc, hst, h0, hs, hrow⟩ := h
  -- The listed indices contain `0` and are closed under successors below `n`.
  have hmem : ∀ l : Fin i.1.length, (l : ℕ) ∈ c.2.2.1 := fun ⟨l, hl⟩ => by
    induction l with
    | zero => exact h0 hl
    | succ l ih => exact hs l (ih (Nat.lt_of_succ_lt hl)) hl
  refine ⟨⟨fun e he => ⟨(harc e he).1, (harc e he).2.1⟩, fun v hv => ?_⟩, ?_⟩
  · -- Ranks grow along every chain of arcs, so no task precedes itself.
    have key : ∀ a b, Relation.TransGen (fun a b => (a, b) ∈ i.2.1) a b →
        c.2.1.getD a 0 < c.2.1.getD b 0 := by
      intro a b hab
      induction hab with
      | single h => exact (harc _ h).2.2.1
      | tail _ h ih => exact ih.trans (harc _ h).2.2.1
    exact lt_irrefl _ (key v v hv)
  · let f : Fin i.1.length → Fin i.2.2.2 := fun l => ⟨c.1.getD l 0, (hst _ (hmem l)).2⟩
    refine ⟨f, fun a b hab => Fin.mk_le_mk.mpr (harc _ hab).2.2.2, fun k => ?_⟩
    by_cases hk : ∃ j, f j = k
    · obtain ⟨j, rfl⟩ := hk
      obtain ⟨hsum, hle⟩ := hrow j (hmem j)
      calc ∑ l ∈ Finset.univ.filter (fun l => f l = f j), i.1.get l
          ≤ ∑ l ∈ Finset.univ.filter (fun l => f l = f j), (c.2.2.2.getD j []).getD l 0 := by
            refine Finset.sum_le_sum fun l hl => ?_
            have hf : c.1.getD l 0 = c.1.getD j 0 :=
              congrArg Fin.val (Finset.mem_filter.mp hl).2
            have := hle l (hmem l) hf
            simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem l.2] using this
        _ ≤ ∑ l : Fin i.1.length, (c.2.2.2.getD j []).getD l 0 :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ ≤ (c.2.2.2.getD j []).sum := sum_fin_getD_le _ _
        _ ≤ i.2.2.1 := hsum
    · rw [Finset.filter_false_of_mem fun j _ hj => hk ⟨j, hj⟩, Finset.sum_empty]
      exact Nat.zero_le _

/-! ### The verifier on raw strings -/

-- The fields of a raw input `delimit x ++ w`: the instance `(times, arcs, c, K)` and the
-- certificate `(stations, ranks, tasks, rows)`.
private abbrev rTimes (s : List Bool) := firstFrame (firstFrame s)
private abbrev rArcs (s : List Bool) := firstFrame (afterFrame (firstFrame s))
private abbrev rCycle (s : List Bool) := firstFrame (afterFrame (afterFrame (firstFrame s)))
private abbrev rBins (s : List Bool) := afterFrame (afterFrame (afterFrame (firstFrame s)))
private abbrev rStations (s : List Bool) := firstFrame (afterFrame s)
private abbrev rRanks (s : List Bool) := firstFrame (afterFrame (afterFrame s))
private abbrev rTasks (s : List Bool) := firstFrame (afterFrame (afterFrame (afterFrame s)))
private abbrev rRows (s : List Bool) := afterFrame (afterFrame (afterFrame (afterFrame s)))

-- Frame `j` of `xs`, and the empty string past the last frame (it decodes to `0` and to `[]`).
private def entryAt (j xs : List Bool) : List Bool := if frameLt j xs then frameAt j xs else []

-- `l + 1` in binary.
private def succ (l : List Bool) : List Bool := encodeNat (decodeNat l + decodeNat [true])

-- Arc `e` joins two tasks, raises the rank and does not lower the station.
private def arcOK (s e : List Bool) : Bool :=
  frameLt (firstFrame e) (rTimes s) && frameLt (afterFrame e) (rTimes s) &&
    decide (decodeNat (entryAt (firstFrame e) (rRanks s)) <
      decodeNat (entryAt (afterFrame e) (rRanks s))) &&
    !decide (decodeNat (entryAt (afterFrame e) (rStations s)) <
      decodeNat (entryAt (firstFrame e) (rStations s)))

-- The listed index `l` is a task, at a station below `K`.
private def taskOK (s l : List Bool) : Bool :=
  frameLt l (rTimes s) && decide (decodeNat (entryAt l (rStations s)) < decodeNat (rBins s))

-- With the listed index `l`, its successor is listed while it is a task.
private def nextOK (s l : List Bool) : Bool :=
  !frameLt (succ l) (rTimes s) ||
    anyF (fun l l' => decide (decodeNat l' = decodeNat (succ l))) l (rTasks s)

-- On `q = delimit s ++ j`: task `l` is at another station than task `j`, or the row of `j` is at
-- least the time of `l`.
private def pairOK (q l : List Bool) : Bool :=
  !decide (decodeNat (entryAt l (rStations (firstFrame q))) =
      decodeNat (entryAt (afterFrame q) (rStations (firstFrame q)))) ||
    !decide (decodeNat (entryAt l (entryAt (afterFrame q) (rRows (firstFrame q)))) <
      decodeNat (entryAt l (rTimes (firstFrame q))))

-- The row of task `j` sums to at most `c` and covers the station of `j`.
private def rowOK (s j : List Bool) : Bool :=
  !decide (decodeNat (rCycle s) <
      decodeNat (firstFrame (Partition.reduceToSubsetSum (entryAt j (rRows s))))) &&
    allF pairOK (delimit s ++ j) (rTasks s)

private def checks (s : List Bool) : Bool :=
  allF arcOK s (rArcs s) && allF taskOK s (rTasks s) &&
    (!frameLt [] (rTimes s) ||
      anyF (fun _ l => decide (decodeNat l = decodeNat [])) [] (rTasks s)) &&
    allF nextOK s (rTasks s) && allF rowOK s (rTasks s)

-- The verifier on an instance string `x` and a certificate string `w`: it runs the checks on
-- `delimit x ++ w`, and both frames of that string must decode.
private def verify (p : List Bool × List Bool) : Bool :=
  let s := delimit p.1 ++ p.2
  checks s && ((bitDecode (α := SimpleAssemblyLineBalancingInstance) (firstFrame s)).isSome &&
    (bitDecode (α := Cert) (afterFrame s)).isSome)

/-! ### The verifier is polynomial-time -/

section Fields

variable {f : List Bool → List Bool} (hf : IsPolyTime f)
include hf

private theorem pTimes : IsPolyTime fun s => rTimes (f s) :=
  (hf.comp polyFirstFrame).comp polyFirstFrame
private theorem pArcs : IsPolyTime fun s => rArcs (f s) :=
  ((hf.comp polyFirstFrame).comp polyAfterFrame).comp polyFirstFrame
private theorem pCycle : IsPolyTime fun s => rCycle (f s) :=
  (((hf.comp polyFirstFrame).comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
private theorem pBins : IsPolyTime fun s => rBins (f s) :=
  (((hf.comp polyFirstFrame).comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
private theorem pStations : IsPolyTime fun s => rStations (f s) :=
  (hf.comp polyAfterFrame).comp polyFirstFrame
private theorem pRanks : IsPolyTime fun s => rRanks (f s) :=
  ((hf.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
private theorem pTasks : IsPolyTime fun s => rTasks (f s) :=
  (((hf.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
private theorem pRows : IsPolyTime fun s => rRows (f s) :=
  (((hf.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame

private theorem pSucc : IsPolyTime fun s => succ (f s) :=
  polyEncodeAdd hf (polyConst [true])

end Fields

private theorem pEntryAt {j xs : List Bool → List Bool} (hj : IsPolyTime j)
    (hxs : IsPolyTime xs) : IsPolyTime fun s => entryAt (j s) (xs s) :=
  polyIte (polyFrameLt hj hxs) (polyFrameAt hj hxs) (polyConst [])

private theorem polyArcOK : IsPolyTime fun s => arcOK (firstFrame s) (afterFrame s) := by
  have hc := polyFirstFrame
  have ha := polyAfterFrame.comp polyFirstFrame
  have hb := polyAfterFrame.comp polyAfterFrame
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (polyFrameLt ha (pTimes hc)) (polyFrameLt hb (pTimes hc)))
    (polyNatLt (pEntryAt ha (pRanks hc)) (pEntryAt hb (pRanks hc))))
    (polyNotB (polyNatLt (pEntryAt hb (pStations hc)) (pEntryAt ha (pStations hc))))

private theorem polyNextOK : IsPolyTime fun s => nextOK (firstFrame s) (afterFrame s) :=
  combine Bool.or (polyNotB (polyFrameLt (pSucc polyAfterFrame) (pTimes polyFirstFrame)))
    (polyAnyF (polyNatEq polyAfterFrame (pSucc polyFirstFrame)) polyAfterFrame
      (pTasks polyFirstFrame))

private theorem polyPairOK : IsPolyTime fun s => pairOK (firstFrame s) (afterFrame s) := by
  have hl := polyAfterFrame
  have hs := polyFirstFrame.comp polyFirstFrame
  have hj := polyFirstFrame.comp polyAfterFrame
  exact combine Bool.or
    (polyNotB (polyNatEq (pEntryAt hl (pStations hs)) (pEntryAt hj (pStations hs))))
    (polyNotB (polyNatLt (pEntryAt hl (pEntryAt hj (pRows hs))) (pEntryAt hl (pTimes hs))))

private theorem polyRowOK : IsPolyTime fun s => rowOK (firstFrame s) (afterFrame s) := by
  have hc := polyFirstFrame
  have hj := polyAfterFrame
  have hsum := ((pEntryAt hj (pRows hc)).comp
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp polyFirstFrame
  exact combine Bool.and (polyNotB (polyNatLt (pCycle hc) hsum))
    (polyAllF polyPairOK (polyPack hc hj) (pTasks hc))

private theorem polyChecks : IsPolyTime checks := by
  have hid : IsPolyTime fun s : List Bool => s := Cslib.Complexity.isPolyTime_id
  have polyTaskOK : IsPolyTime fun s => taskOK (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameLt polyAfterFrame (pTimes polyFirstFrame))
      (polyNatLt (pEntryAt polyAfterFrame (pStations polyFirstFrame)) (pBins polyFirstFrame))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyAllF polyArcOK hid (pArcs hid)) (polyAllF polyTaskOK hid (pTasks hid)))
    (combine Bool.or (polyNotB (polyFrameLt (polyConst []) (pTimes hid)))
      (polyAnyF (polyNatEq polyAfterFrame (polyConst [])) (polyConst []) (pTasks hid))))
    (polyAllF polyNextOK hid (pTasks hid))) (polyAllF polyRowOK hid (pTasks hid))

private theorem polyVerify : IsPolyTime verify := by
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hi : PolyDecodable SimpleAssemblyLineBalancingInstance :=
    polyDecodable_prod hl (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn hn))
      (polyDecodable_prod hn hn))
  have hc : PolyDecodable Cert :=
    polyDecodable_prod hl (polyDecodable_prod hl (polyDecodable_prod hl (polyDecodable_list hl)))
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  -- On the encoding of a pair `(x, w)` of bit strings, this computes `delimit x ++ w`.
  have hs := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
  refine polyFromRaw (combine Bool.and (hs.comp polyChecks) (combine Bool.and
    (hi _ (hs.comp polyFirstFrame)) (hc _ (hs.comp polyAfterFrame)))) fun p => ?_
  rw [show bitEncode p = delimit (bitEncode p.1) ++ bitEncode p.2 from rfl]
  simp only [verify, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode]

/-! ### What the verifier computes -/

private theorem fields {x w : List Bool} {z : Input} (hi : bitDecode x = some z.1)
    (hc : bitDecode w = some z.2) :
    let s := delimit x ++ w
    bitDecode (rTimes s) = some z.1.1 ∧ bitDecode (rArcs s) = some z.1.2.1 ∧
      decodeNat (rCycle s) = z.1.2.2.1 ∧ decodeNat (rBins s) = z.1.2.2.2 ∧
      bitDecode (rStations s) = some z.2.1 ∧ bitDecode (rRanks s) = some z.2.2.1 ∧
      bitDecode (rTasks s) = some z.2.2.2.1 ∧ bitDecode (rRows s) = some z.2.2.2.2 := by
  simp only [rTimes, rArcs, rCycle, rBins, rStations, rRanks, rTasks, rRows, firstFrame_delimit,
    afterFrame_delimit]
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hi
  obtain ⟨h₃, h₄⟩ := decode_pair_fields h₂
  obtain ⟨h₅, h₆⟩ := decode_pair_fields h₄
  obtain ⟨h₇, h₈⟩ := decode_pair_fields hc
  obtain ⟨h₉, h₁₀⟩ := decode_pair_fields h₈
  obtain ⟨h₁₁, h₁₂⟩ := decode_pair_fields h₁₀
  exact ⟨h₁, h₃, Option.some.inj h₅, Option.some.inj h₆, h₇, h₉, h₁₁, h₁₂⟩

private theorem decode_entryAt {α : Type} [BitstringEncoding α] {xs : List Bool} {l : List α}
    (h : bitDecode xs = some l) (j : List Bool) {d : α} (hd : bitDecode (α := α) [] = some d) :
    bitDecode (entryAt j xs) = some (l.getD (decodeNat j) d) := by
  unfold entryAt
  simp only [frameLt_decode h]
  split
  · next hj =>
    have hj' : decodeNat j < l.length := by simpa using hj
    rw [frameAt_decode h hj']
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
  · next hj =>
    have hj' : ¬decodeNat j < l.length := by simpa using hj
    rw [hd]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj')]

private theorem nat_entryAt {xs : List Bool} {l : List ℕ} (h : bitDecode xs = some l)
    (j : List Bool) : decodeNat (entryAt j xs) = l.getD (decodeNat j) 0 :=
  Option.some.inj (decode_entryAt h j rfl)

private theorem decodeNat_succ (l : List Bool) : decodeNat (succ l) = decodeNat l + 1 :=
  decode_encodeNat _

private theorem checks_iff {s : List Bool} {z : Input} (hT : bitDecode (rTimes s) = some z.1.1)
    (hA : bitDecode (rArcs s) = some z.1.2.1) (hC : decodeNat (rCycle s) = z.1.2.2.1)
    (hK : decodeNat (rBins s) = z.1.2.2.2) (hS : bitDecode (rStations s) = some z.2.1)
    (hR : bitDecode (rRanks s) = some z.2.2.1) (hL : bitDecode (rTasks s) = some z.2.2.2.1)
    (hW : bitDecode (rRows s) = some z.2.2.2.2) : checks s = true ↔ Accepts z := by
  have hrow : ∀ j, bitDecode (α := List ℕ) (entryAt j (rRows s)) =
      some (z.2.2.2.2.getD (decodeNat j) []) := fun j => decode_entryAt hW j rfl
  have h₁ : allF arcOK s (rArcs s) = z.1.2.1.all fun e =>
      decide (e.1 < z.1.1.length) && decide (e.2 < z.1.1.length) &&
        decide (z.2.2.1.getD e.1 0 < z.2.2.1.getD e.2 0) &&
        !decide (z.2.1.getD e.2 0 < z.2.1.getD e.1 0) := by
    refine allF_decode hA fun b e hb => ?_
    obtain ⟨hb₁, hb₂⟩ := decode_pair_fields hb
    simp only [arcOK, frameLt_decode hT, nat_entryAt hR, nat_entryAt hS, Option.some.inj hb₁,
      Option.some.inj hb₂]
  have h₂ : allF taskOK s (rTasks s) = z.2.2.2.1.all fun l =>
      decide (l < z.1.1.length) && decide (z.2.1.getD l 0 < z.1.2.2.2) := by
    refine allF_decode hL fun b l hb => ?_
    simp only [taskOK, frameLt_decode hT, nat_entryAt hS, hK, Option.some.inj hb]
  have h₃ : anyF (fun _ l => decide (decodeNat l = decodeNat [])) [] (rTasks s) =
      z.2.2.2.1.any fun l => decide (l = 0) :=
    anyF_decode hL fun b l hb => by simp only [Option.some.inj hb]; rfl
  have h₄ : allF nextOK s (rTasks s) = z.2.2.2.1.all fun l =>
      !decide (l + 1 < z.1.1.length) || z.2.2.2.1.any fun l' => decide (l' = l + 1) := by
    refine allF_decode hL fun b l hb => ?_
    have hl : decodeNat b = l := Option.some.inj hb
    have hn : anyF (fun l l' => decide (decodeNat l' = decodeNat (succ l))) b (rTasks s) =
        z.2.2.2.1.any fun l' => decide (l' = l + 1) :=
      anyF_decode hL fun b' l' hb' => by
        simp only [Option.some.inj hb', decodeNat_succ, hl]
    rw [nextOK, hn]
    simp only [frameLt_decode hT, decodeNat_succ, hl]
  have h₅ : allF rowOK s (rTasks s) = z.2.2.2.1.all fun j =>
      !decide (z.1.2.2.1 < (z.2.2.2.2.getD j []).sum) && z.2.2.2.1.all fun l =>
        !decide (z.2.1.getD l 0 = z.2.1.getD j 0) ||
          !decide ((z.2.2.2.2.getD j []).getD l 0 < z.1.1.getD l 0) := by
    refine allF_decode hL fun b j hb => ?_
    have hj : decodeNat b = j := Option.some.inj hb
    have hp : allF pairOK (delimit s ++ b) (rTasks s) = z.2.2.2.1.all fun l =>
        !decide (z.2.1.getD l 0 = z.2.1.getD j 0) ||
          !decide ((z.2.2.2.2.getD j []).getD l 0 < z.1.1.getD l 0) := by
      refine allF_decode hL fun b' l hb' => ?_
      simp only [pairOK, firstFrame_delimit, afterFrame_delimit, nat_entryAt hS,
        nat_entryAt hT, nat_entryAt (hrow b), hj, Option.some.inj hb']
    -- The sum field of the PARTITION-to-SUBSET-SUM map is the sum of the row.
    have hsum : decodeNat (firstFrame (Partition.reduceToSubsetSum (entryAt b (rRows s)))) =
        (z.2.2.2.2.getD j []).sum := by
      simp only [Partition.reduceToSubsetSum, hrow b, Cslib.Complexity.Karp.encodeSS,
        firstFrame_delimit, decode_encodeNat, hj]
    simp only [rowOK, hC, hsum, hp]
  have hz : decodeNat [] = 0 := rfl
  rw [checks, h₁, h₂, h₃, h₄, h₅, frameLt_decode hT, hz]
  simp only [Accepts, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, imp_iff_not_or,
    exists_eq_right, and_assoc]

private theorem verify_iff {x w : List Bool} {i : SimpleAssemblyLineBalancingInstance} {c : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = true ↔ Accepts (i, c) := by
  obtain ⟨hT, hA, hC, hK, hS, hR, hL, hW⟩ := fields (z := (i, c)) hx hw
  rw [← checks_iff hT hA hC hK hS hR hL hW]
  simp only [verify, firstFrame_delimit, afterFrame_delimit, hx, hw, Option.isSome_some,
    Bool.and_true]

-- A string that does not decode, as the instance or as the certificate, is rejected.
private theorem verify_of_none {x w : List Bool}
    (h : bitDecode (α := SimpleAssemblyLineBalancingInstance) x = none ∨
      bitDecode (α := Cert) w = none) : verify (x, w) = false := by
  rcases h with h | h <;> simp [verify, h]

/-! ### Completeness -/

section Sizes

-- Entrywise smaller naturals take no more bits.
private theorem length_bitEncode_le_of_forall₂ {as bs : List ℕ} (h : List.Forall₂ (· ≤ ·) as bs) :
    (bitEncode as).length ≤ (bitEncode bs).length := by
  induction h with
  | nil => exact le_rfl
  | @cons a b as bs hab _ ih =>
    change (delimit (bitEncode a) ++ bitEncode as).length ≤
      (delimit (bitEncode b) ++ bitEncode bs).length
    rw [List.length_append, List.length_append, length_delimit, length_delimit,
      BinaryNatEncoding.length_bitEncode, BinaryNatEncoding.length_bitEncode]
    have := Nat.size_le_size hab
    omega

-- The number of stations of an instance decoded from `x` has at most `|x| + 1` bits.
private theorem size_bins_le {x : List Bool} {i : SimpleAssemblyLineBalancingInstance}
    (hx : bitDecode x = some i) : i.2.2.2.size ≤ x.length + 1 := by
  obtain ⟨t, a, cy, K⟩ := i
  obtain ⟨p, r, rfl, -, hr⟩ := decoded_pair_parts hx
  obtain ⟨p', r', rfl, -, hr'⟩ := decoded_pair_parts hr
  have := NatPair.decoded_payload_length_le hr'
  rw [BinaryNatEncoding.length_encodeNat, BinaryNatEncoding.length_encodeNat] at this
  simp only [List.length_append, length_delimit]
  omega

end Sizes

-- The certificate length bound, as a function of a size parameter `N`.
private def bound (N : ℕ) : ℕ := 7 * (N * (2 * N + 1)) + 3

private noncomputable def certPoly : Polynomial ℕ :=
  7 * ((3 * Polynomial.X + 3) * (2 * (3 * Polynomial.X + 3) + 1)) + 3

private theorem certPoly_eval (L : ℕ) : certPoly.eval L = bound (3 * L + 3) := by
  simp [certPoly, bound]

private theorem complete {x : List Bool} {i : SimpleAssemblyLineBalancingInstance}
    (hx : bitDecode x = some i) (hwf : WellFormed i)
    (hf : SimpleAssemblyLineBalancingFeasible i) :
    ∃ c : Cert, Accepts (i, c) ∧ (bitEncode c).length ≤ certPoly.eval x.length := by
  classical
  obtain ⟨f, hfa, hfs⟩ := hf
  -- The rank of a task: the number of tasks that precede it.
  let R : ℕ → ℕ → Prop := fun a b => (a, b) ∈ i.2.1
  let rk : Fin i.1.length → ℕ := fun v =>
    (Finset.univ.filter fun u : Fin i.1.length => Relation.TransGen R u v).card
  have hrk : ∀ v, rk v < i.1.length := fun v =>
    calc rk v < (Finset.univ : Finset (Fin i.1.length)).card :=
          Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨v, Finset.mem_univ _, hwf.2 v⟩)
      _ = i.1.length := Finset.card_fin _
  have hmono : ∀ a b : Fin i.1.length, R a b → rk a < rk b := fun a b hab => by
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun u hu => ?_).mpr
      ⟨a, ?_, ?_⟩)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hu).2.tail hab⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.TransGen.single hab⟩
    · exact fun h => hwf.2 a (Finset.mem_filter.mp h).2
  -- The row of task `j`: the times of the tasks at its station, and zero for the others.
  let row : Fin i.1.length → List ℕ := fun j =>
    List.ofFn fun l : Fin i.1.length => if f l = f j then i.1.get l else 0
  let c : Cert := (List.ofFn fun l => (f l : ℕ), List.ofFn rk, List.range i.1.length,
    List.ofFn row)
  have hst : ∀ l (hl : l < i.1.length), c.1.getD l 0 = f ⟨l, hl⟩ := fun l hl => by
    simp [c, List.getD_eq_getElem?_getD, hl]
  have hrank : ∀ l (hl : l < i.1.length), c.2.1.getD l 0 = rk ⟨l, hl⟩ := fun l hl => by
    simp [c, List.getD_eq_getElem?_getD, hl]
  have hrow : ∀ j (hj : j < i.1.length), c.2.2.2.getD j [] = row ⟨j, hj⟩ := fun j hj => by
    simp [c, List.getD_eq_getElem?_getD, hj]
  refine ⟨c, ⟨fun e he => ?_, fun l hl => ?_, fun h => List.mem_range.mpr h,
    fun l _ h => List.mem_range.mpr h, fun j hj => ?_⟩, ?_⟩
  · obtain ⟨h₁, h₂⟩ := hwf.1 e he
    refine ⟨h₁, h₂, ?_, ?_⟩
    · rw [hrank _ h₁, hrank _ h₂]
      exact hmono ⟨e.1, h₁⟩ ⟨e.2, h₂⟩ he
    · rw [hst _ h₁, hst _ h₂]
      exact hfa ⟨e.1, h₁⟩ ⟨e.2, h₂⟩ he
  · have hl' : l < i.1.length := List.mem_range.mp hl
    exact ⟨hl', by rw [hst _ hl']; exact (f _).2⟩
  · have hj' : j < i.1.length := List.mem_range.mp hj
    rw [hrow _ hj']
    refine ⟨?_, fun l hl hfl => ?_⟩
    · rw [List.sum_ofFn, ← Finset.sum_filter]
      exact hfs (f ⟨j, hj'⟩)
    · have hl' : l < i.1.length := List.mem_range.mp hl
      rw [hst _ hl', hst _ hj'] at hfl
      have hfl' : f ⟨l, hl'⟩ = f ⟨j, hj'⟩ := Fin.ext hfl
      simp [row, List.getD_eq_getElem?_getD, hl', hfl']
  · -- The size of the certificate.
    obtain ⟨p, r, hxr, hp, -⟩ := decoded_pair_parts hx
    have hn : i.1.length ≤ x.length := decoded_fst_list_length_le hx
    have hE : (bitEncode i.1).length ≤ 3 * x.length := by
      have := decoded_list_nat_encode_length_le hp
      rw [hxr, List.length_append, length_delimit]
      omega
    have hK := size_bins_le hx
    rw [certPoly_eval]
    set N := 3 * x.length + 3 with hN
    have h₁ : (bitEncode c.1).length ≤ N * (2 * N + 1) := by
      refine (list_nat_encode_length_le _ N fun a ha => ?_).trans
        (Nat.mul_le_mul_right _ (by simp [c]; omega))
      obtain ⟨l, rfl⟩ := List.mem_ofFn.mp ha
      have := Nat.size_le_size (f l).2.le
      omega
    have h₂ : (bitEncode c.2.1).length ≤ N * (2 * N + 1) := by
      refine (bounded_nat_list_encode_length_le _ i.1.length (by simp [c])
        fun a ha => ?_).trans (Nat.mul_le_mul (by omega) (by omega))
      obtain ⟨l, rfl⟩ := List.mem_ofFn.mp ha
      exact hrk l
    have h₃ : (bitEncode c.2.2.1).length ≤ N * (2 * N + 1) :=
      (bounded_nat_list_encode_length_le _ i.1.length (by simp)
        fun a ha => List.mem_range.mp ha).trans (Nat.mul_le_mul (by omega) (by omega))
    have h₄ : (bitEncode c.2.2.2).length ≤ N * (2 * N + 1) := by
      refine (MaximumWeightConnectedSubgraph.length_encode_list_le N _ fun r hr => ?_).trans
        (Nat.mul_le_mul_right _ (by simp [c]; omega))
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
      refine (length_bitEncode_le_of_forall₂ (bs := i.1) ?_).trans (by omega)
      rw [List.forall₂_iff_get]
      refine ⟨by simp [row], fun k h₁ h₂ => ?_⟩
      simp only [row, List.get_ofFn]
      split_ifs
      · exact le_rfl
      · exact Nat.zero_le _
    rw [show bitEncode c = delimit (bitEncode c.1) ++ (delimit (bitEncode c.2.1) ++
      (delimit (bitEncode c.2.2.1) ++ bitEncode c.2.2.2)) from rfl]
    simp only [List.length_append, length_delimit]
    unfold bound
    omega

/-! ### Membership in NP -/

/-- **SIMPLE ASSEMBLY LINE BALANCING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem simpleAssemblyLineBalancing_mem_NP :
    simpleAssemblyLineBalancingDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨certPoly, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := SimpleAssemblyLineBalancingInstance) x with
  | none => simp [simpleAssemblyLineBalancingDec, hx, verify_of_none (Or.inl hx)]
  | some i =>
    simp only [simpleAssemblyLineBalancingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hl⟩ := complete hx hw hf
      exact ⟨bitEncode c, hl, (verify_iff hx (bitDecode_bitEncode c)).mpr hc⟩
    · rintro ⟨w, -, h⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify_of_none (Or.inr hw)] at h
      | some c => exact sound ((verify_iff hx hw).mp h)

end MetaMathlibExt.Complexity.NPComplete.SimpleAssemblyLineBalancing
