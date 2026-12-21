/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SingleServerTwoMachinesUnitSetupMaxLatenessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Data.List.OfFn

/-!
# TWO PARALLEL MACHINES WITH A SINGLE SERVER, unit setups, maximum lateness, belongs to NP

A certificate has one row `((k, m), (t, c))` per job, in the order of the input: the index `k` of
the row, the machine `m` of the job, the start `t` of its setup and its completion time `c`. The
check `check i rs` asks that

* there is at least one job, and there are as many rows as jobs;
* the row of each job `(p, d)` has `m < 2`, `c = t + 1 + p` and `c + K⁻ ≤ d + K⁺`;
* every row records its index (`indexed`): the first row records `0`, and a row recording `k`
  has `k` below the number of rows and, when `k + 1` is an index, the row at `k + 1` records
  `k + 1`, so that the row at every index `j` records `j`;
* two rows recording different indices start their setups at different times and, on the same
  machine, occupy disjoint intervals `[t, c)` (`separated`).

* `check_sound`: a passing certificate gives a well-formed instance with a schedule whose maximum
  lateness is at most `K`; `check_complete`: for a well-formed instance, the rows `rowsOf` of a
  schedule meeting the lateness bound pass the check, and their encoding has at most
  `|x| (16 |x| + 29)` bits on an encoding `x` of the instance
  (`length_rowsOf_le`, with the public
  `MetaMathlibExt.Complexity.NPComplete.MinimumEquivalentDigraph.size_decodeNat_le` and
  `MetaMathlibExt.Complexity.NPComplete.MinimumEquivalentDigraph.length_encode_list_le`).
* `verify`: the check read on bit strings with the loops over frames of
  `Cslib.Complexity.PolynomialEncoding.FrameLoop`, adding binary payloads with
  `Cslib.Complexity.PolynomialEncoding.FrameLoop.polyEncodeAdd` (`polyVerify`); `verify_eq`
  relates it to `check`.
* `singleServerTwoMachinesUnitSetupMaxLateness_mem_NP`: the problem belongs to NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesUnitSetupMaxLateness

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupMakespan
  (IsSingleServerSchedule)
open MetaMathlibExt.Complexity.NPComplete.MinimumEquivalentDigraph
  (size_decodeNat_le length_encode_list_le)

-- A certificate row `((k, m), (t, c))`: index and machine, setup start and completion time.
local notation "Row" => (ℕ × ℕ) × (ℕ × ℕ)

-- The row of `rs` at index `k`, the zero row past the end of `rs`.
local notation "rowAt" rs:max k:max => List.getD rs k (((0, 0), (0, 0)) : (ℕ × ℕ) × (ℕ × ℕ))

/-! ### The check on decoded instances -/

/-- For the bound `(K⁺, K⁻)` and a job `(p, d)`, given together as `((K⁺, K⁻), (p, d))`, the row
`r` fits the job: its machine is `0` or `1`, its completion time is `t + 1 + p`, and
`c + K⁻ ≤ d + K⁺`. -/
private def fits (job r : Row) : Bool :=
  decide (r.1.2 < 2) && decide (r.2.2 = r.2.1 + 1 + job.2.1) &&
    !decide (job.2.2 + job.1.1 < r.2.2 + job.1.2)

/-- Every row records its index: a first row records `0`, and a row recording `k` has `k` below
the number of rows and, when `k + 1` is an index, the row at `k + 1` records `k + 1`. -/
private def indexed (rs : List Row) : Bool :=
  (!decide (0 < rs.length) || decide ((rowAt rs 0).1.1 = 0)) &&
    rs.all fun r => decide (r.1.1 < rs.length) &&
      (!decide (r.1.1 + 1 < rs.length) || decide ((rowAt rs (r.1.1 + 1)).1.1 = r.1.1 + 1))

/-- Two rows recording different indices start their setups at different times and, on the same
machine, occupy disjoint intervals `[t, c)`. -/
private def separated (r r' : Row) : Bool :=
  decide (r.1.1 = r'.1.1 ∨ r.2.1 ≠ r'.2.1 ∧ (r.1.2 ≠ r'.1.2 ∨ r.2.2 ≤ r'.2.1 ∨ r'.2.2 ≤ r.2.1))

/-- The check of a list of rows against a decoded instance. -/
private def check (i : SingleServerTwoMachinesUnitSetupMaxLatenessInstance) (rs : List Row) :
    Bool :=
  i.1.any (fun _ => true) &&
    (decide (i.1.length = rs.length) &&
      (i.1.zip rs).all fun z => fits (i.2, z.1) z.2) &&
    indexed rs && rs.all fun r => rs.all (separated r)

/-- The rows of a list that passes `indexed` record their indices. -/
private theorem index_of_indexed {rs : List Row} (h : indexed rs = true) :
    ∀ k (hk : k < rs.length), rs[k].1.1 = k := by
  simp only [indexed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hfirst, hnext⟩ := h
  intro k
  induction k with
  | zero =>
    intro hk
    rcases hfirst with h0 | h0
    · exact absurd hk h0
    · rwa [List.getD_eq_getElem _ _ hk] at h0
  | succ k ih =>
    intro hk
    have hr := (hnext rs[k] (List.getElem_mem (Nat.lt_of_succ_lt hk))).2
    rw [ih (Nat.lt_of_succ_lt hk)] at hr
    rcases hr with h1 | h1
    · exact absurd hk h1
    · rwa [List.getD_eq_getElem _ _ hk] at h1

/-- **Soundness.** A passing list of rows gives a well-formed instance with a single-server
schedule of maximum lateness at most `K`. -/
private theorem check_sound {i : SingleServerTwoMachinesUnitSetupMaxLatenessInstance}
    {rs : List Row} (h : check i rs = true) :
    WellFormed i ∧ SingleServerTwoMachinesUnitSetupMaxLatenessFeasible i := by
  obtain ⟨jobs, K⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hne, hlen, hfit⟩, hind⟩, hsep⟩ := h
  have hpos := index_of_indexed hind
  refine ⟨by rintro rfl; simp at hne, ?_⟩
  -- The row of job `j` is the row at its position in the input.
  have hrow (j : Fin jobs.length) : (j : ℕ) < rs.length := by have := j.isLt; omega
  have hz (j : Fin jobs.length) : fits (K, jobs.get j) rs[(j : ℕ)] = true := by
    have hm := hfit _ (List.getElem_mem (l := jobs.zip rs) (n := j)
      (by simpa [List.length_zip, hlen] using hrow j))
    simpa only [List.getElem_zip, List.get_eq_getElem] using hm
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt] at hz
  -- Two different jobs record different indices, so their rows are separated.
  have hapart (j k : Fin jobs.length) (hjk : j ≠ k) :
      rs[(j : ℕ)].2.1 ≠ rs[(k : ℕ)].2.1 ∧ (rs[(j : ℕ)].1.2 = rs[(k : ℕ)].1.2 →
        rs[(j : ℕ)].2.2 ≤ rs[(k : ℕ)].2.1 ∨ rs[(k : ℕ)].2.2 ≤ rs[(j : ℕ)].2.1) := by
    have hs := hsep _ (List.getElem_mem (hrow j)) _ (List.getElem_mem (hrow k))
    have hidx : rs[(j : ℕ)].1.1 ≠ rs[(k : ℕ)].1.1 := by
      rw [hpos _ (hrow j), hpos _ (hrow k)]
      exact fun e => hjk (Fin.ext e)
    simp only [separated, decide_eq_true_eq, hidx, false_or] at hs
    exact ⟨hs.1, fun hm => hs.2.resolve_left (not_not_intro hm)⟩
  refine ⟨fun j => ⟨rs[(j : ℕ)].1.2, (hz j).1.1⟩, fun j => rs[(j : ℕ)].2.1, ⟨?_, ?_⟩, ?_⟩
  · intro j k hjk
    have hne' := (hapart j k hjk).1
    refine Finset.disjoint_left.2 fun x hx hy => ?_
    simp only [Finset.mem_Ico] at hx hy
    omega
  · intro j k hjk hm
    have hor := (hapart j k hjk).2 (congrArg Fin.val hm)
    have hcj := (hz j).1.2
    have hck := (hz k).1.2
    refine Finset.disjoint_left.2 fun x hx hy => ?_
    simp only [Finset.mem_Ico, List.get_eq_getElem] at hx hy hcj hck
    omega
  · intro j
    have hcj := (hz j).1.2
    have hlate := (hz j).2
    simp only [List.get_eq_getElem] at hcj hlate ⊢
    omega

/-- The rows of a schedule `(μ, t)`: the row of job `k` is `((k, μ k), (t k, t k + 1 + p_k))`. -/
private def rowsOf (i : SingleServerTwoMachinesUnitSetupMaxLatenessInstance)
    (μ : Fin i.1.length → Fin 2) (t : Fin i.1.length → ℕ) : List Row :=
  List.ofFn fun k => (((k : ℕ), (μ k : ℕ)), (t k, t k + 1 + (i.1.get k).1))

/-- **Completeness.** For a well-formed instance, the rows of a schedule meeting the lateness bound
pass the check. -/
private theorem check_complete {i : SingleServerTwoMachinesUnitSetupMaxLatenessInstance}
    (hW : WellFormed i) {μ : Fin i.1.length → Fin 2} {t : Fin i.1.length → ℕ}
    (hS : IsSingleServerSchedule (fun _ => 1) (fun j => (i.1.get j).1) μ t)
    (hL : ∀ j, t j + 1 + (i.1.get j).1 + i.2.2 ≤ (i.1.get j).2 + i.2.1) :
    check i (rowsOf i μ t) = true := by
  obtain ⟨hsetup, hmach⟩ := hS
  have hlen : (rowsOf i μ t).length = i.1.length := List.length_ofFn
  have hget (k : ℕ) (hk : k < (rowsOf i μ t).length) :
      (rowsOf i μ t)[k] = ((k, (μ ⟨k, hlen ▸ hk⟩ : ℕ)), (t ⟨k, hlen ▸ hk⟩,
        t ⟨k, hlen ▸ hk⟩ + 1 + (i.1.get ⟨k, hlen ▸ hk⟩).1)) := by
    simp [rowsOf]
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, hlen.symm, ?_⟩, ?_⟩, ?_⟩
  · cases h : i.1 with
    | nil => exact absurd h hW
    | cons a l => rfl
  · intro z hz
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
    have hk' : k < (rowsOf i μ t).length := by simp [List.length_zip] at hk; omega
    have hki : k < i.1.length := hlen ▸ hk'
    rw [List.getElem_zip, hget k hk']
    have := hL ⟨k, hki⟩
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt, List.get_eq_getElem] at this ⊢
    exact ⟨⟨(μ ⟨k, hki⟩).isLt, trivial⟩, by omega⟩
  · simp only [indexed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true]
    refine ⟨?_, fun r hr => ?_⟩
    · by_cases h0 : 0 < (rowsOf i μ t).length
      · exact Or.inr (by rw [List.getD_eq_getElem _ _ h0, hget 0 h0])
      · exact Or.inl h0
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
      rw [hget k hk]
      refine ⟨hk, ?_⟩
      by_cases h1 : k + 1 < (rowsOf i μ t).length
      · exact Or.inr (by rw [List.getD_eq_getElem _ _ h1, hget (k + 1) h1])
      · exact Or.inl h1
  · intro r hr r' hr'
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr'
    rw [hget j hj, hget k hk]
    by_cases hjk : j = k
    · subst hjk
      simp [separated]
    · have hne : (⟨j, hlen ▸ hj⟩ : Fin i.1.length) ≠ ⟨k, hlen ▸ hk⟩ :=
        fun e => hjk (congrArg Fin.val e)
      have hs := hsetup _ _ hne
      have hstart : t ⟨j, hlen ▸ hj⟩ ≠ t ⟨k, hlen ▸ hk⟩ := by
        intro e
        rw [e] at hs
        have hmem : t ⟨k, hlen ▸ hk⟩ ∈ Finset.Ico (t ⟨k, hlen ▸ hk⟩) (t ⟨k, hlen ▸ hk⟩ + 1) := by
          simp
        exact Finset.disjoint_left.1 hs hmem hmem
      simp only [separated, decide_eq_true_eq, hjk, false_or, ne_eq, hstart, not_false_eq_true,
        true_and]
      by_cases hm : (μ ⟨j, hlen ▸ hj⟩ : ℕ) = μ ⟨k, hlen ▸ hk⟩
      · have hd := hmach _ _ hne (Fin.ext hm)
        rw [Finset.disjoint_iff_ne] at hd
        by_contra hcon
        simp only [not_or, not_le] at hcon
        rcases le_total (t ⟨j, hlen ▸ hj⟩) (t ⟨k, hlen ▸ hk⟩) with hle | hle
        · exact hd (t ⟨k, hlen ▸ hk⟩) (by simp only [Finset.mem_Ico]; omega)
            (t ⟨k, hlen ▸ hk⟩) (by simp only [Finset.mem_Ico]; omega) rfl
        · exact hd (t ⟨j, hlen ▸ hj⟩) (by simp only [Finset.mem_Ico]; omega)
            (t ⟨j, hlen ▸ hj⟩) (by simp only [Finset.mem_Ico]; omega) rfl
      · exact Or.inl hm

/-! ### Reading the check on bit strings -/

/-- The row read from a bit string: its two pairs of fields as binary naturals, canonical or
not. -/
private def readRow (s : List Bool) : Row :=
  ((decodeNat (firstFrame (firstFrame s)), decodeNat (afterFrame (firstFrame s))),
    (decodeNat (firstFrame (afterFrame s)), decodeNat (afterFrame (afterFrame s))))

private theorem readRow_eq {s : List Bool} {r : Row} (h : bitDecode s = some r) :
    readRow s = r := by
  have halves := decode_pair_fields h
  have hleft := decode_pair_fields halves.1
  have hright := decode_pair_fields halves.2
  exact Prod.ext (Prod.ext (Option.some.inj hleft.1) (Option.some.inj hleft.2))
    (Prod.ext (Option.some.inj hright.1) (Option.some.inj hright.2))

/-- The fit of a row, read from the bound, the job and the row as bit strings: the bound and the
job together are read like a row. -/
private def fitsRaw (bound job s : List Bool) : Bool :=
  fits (readRow (delimit bound ++ job)) (readRow s)

/-- The binary natural `k + 1` for a bit string `b` read as the binary natural `k`. -/
private def succBits (b : List Bool) : List Bool := encodeNat (decodeNat b + 1)

/-- The index check read on the bit string `w` of the rows. -/
private def indexedRaw (w : List Bool) : Bool :=
  (!frameLt [] w || decide (decodeNat (firstFrame (firstFrame (frameAt [] w))) = 0)) &&
    allF (fun ws s => frameLt (firstFrame (firstFrame s)) ws &&
      (!frameLt (succBits (firstFrame (firstFrame s))) ws ||
        decide (decodeNat (firstFrame (firstFrame (frameAt (succBits (firstFrame (firstFrame s)))
          ws))) = decodeNat (succBits (firstFrame (firstFrame s)))))) w w

/-- The comparison of all pairs of rows read on the bit string `w` of the rows. -/
private def separatedRaw (w : List Bool) : Bool :=
  allF (fun ws s => allF (fun a b => separated (readRow a) (readRow b)) s ws) w w

/-- The verifier: both bit strings decode, and the check passes on them. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := SingleServerTwoMachinesUnitSetupMaxLatenessInstance) q.1).isSome &&
    (bitDecode (α := List Row) q.2).isSome &&
    (anyF (fun _ _ => true) [] (firstFrame q.1) &&
      all2 fitsRaw (afterFrame q.1) (firstFrame q.1) q.2 && indexedRaw q.2 && separatedRaw q.2)

private theorem indexedRaw_eq {w : List Bool} {rs : List Row} (hw : bitDecode w = some rs) :
    indexedRaw w = indexed rs := by
  -- A frame at an index below the number of rows reads as the row there.
  have hat {j : List Bool} (hj : decodeNat j < rs.length) :
      decodeNat (firstFrame (firstFrame (frameAt j w))) = (rowAt rs (decodeNat j)).1.1 := by
    rw [List.getD_eq_getElem _ _ hj, ← readRow_eq (frameAt_decode hw hj)]
    rfl
  have hsucc (b : List Bool) : decodeNat (succBits b) = decodeNat b + 1 :=
    decode_encodeNat _
  unfold indexedRaw indexed
  rw [frameLt_decode hw, allF_decode (Q := fun r => decide (r.1.1 < rs.length) &&
      (!decide (r.1.1 + 1 < rs.length) || decide ((rowAt rs (r.1.1 + 1)).1.1 = r.1.1 + 1))) hw]
  · congr 1
    have h0 : decodeNat ([] : List Bool) = 0 := rfl
    by_cases hl : 0 < rs.length
    · rw [hat (by rwa [h0]), h0]
    · simp [h0, hl]
  · intro s r hs
    rw [frameLt_decode hw, frameLt_decode hw, hsucc, ← readRow_eq hs]
    by_cases hl : decodeNat (firstFrame (firstFrame s)) + 1 < rs.length
    · rw [hat (by rwa [hsucc]), hsucc]
      rfl
    · simp only [hl, readRow, decide_false, Bool.not_false, Bool.true_or, Bool.and_true]
      exact decide_eq_decide.mpr Iff.rfl

private theorem verify_eq {x w : List Bool}
    {i : SingleServerTwoMachinesUnitSetupMaxLatenessInstance} {rs : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some rs) : verify (x, w) = check i rs := by
  obtain ⟨hjobs, hK⟩ := decode_pair_fields hx
  obtain ⟨hK₁, hK₂⟩ := decode_pair_fields hK
  have hany := anyF_decode (P := fun _ _ => true) (Q := fun _ => true) (c := [])
    hjobs (fun _ _ _ => rfl)
  have hall := all2_decode (P := fitsRaw) (Q := fun job r => fits (i.2, job) r)
    (c := afterFrame x) hjobs hw (fun b s job r hb hs => by
      obtain ⟨hp, hd⟩ := decode_pair_fields hb
      rw [fitsRaw, readRow_eq hs]
      simp only [readRow, firstFrame_delimit, afterFrame_delimit, Option.some.inj hp,
        Option.some.inj hd, Option.some.inj hK₁, Option.some.inj hK₂])
  have hsep := allF_decode (P := fun ws s => allF (fun a b => separated (readRow a) (readRow b))
      s ws) (Q := fun r => rs.all (separated r)) (c := w) hw (fun s r hs => by
    rw [allF_decode (Q := separated r) hw (fun b r' hb => by rw [readRow_eq hs, readRow_eq hb])])
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, hany, hall, indexedRaw_eq hw,
    separatedRaw, hsep, check]

/-! ### Polynomial time -/

private theorem polyFitsRaw : IsPolyTime fun s =>
    fitsRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  -- The fields of the bound, the job and the row; `a.comp b` applies `a` first.
  have kp := f.comp f
  have km := f.comp g
  have jp := (g.comp f).comp f
  have jd := (g.comp f).comp g
  have row := g.comp g
  have rm := (row.comp f).comp g
  have rt := (row.comp g).comp f
  have rc := (row.comp g).comp g
  have hm := polyNatLt rm (polyConst (encodeNat 2))
  have hc := polyNatEq rc (polyEncodeAdd (polyEncodeAdd rt (polyConst (encodeNat 1))) jp)
  have hl := polyNotB (polyNatLt (polyEncodeAdd jd kp) (polyEncodeAdd rc km))
  have h := combine Bool.and (combine Bool.and hm hc) hl
  convert h using 2 with s
  simp only [fitsRaw, fits, readRow, decode_encodeNat, Function.comp_apply, firstFrame_delimit,
    afterFrame_delimit]
  rfl

private theorem polyIndexedRaw {w : List Bool → List Bool} (hw : IsPolyTime w) :
    IsPolyTime fun s => indexedRaw (w s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have e := polyConst ([] : List Bool)
  have first := combine Bool.or (polyNotB (polyFrameLt e hw))
    (polyNatEq (((polyFrameAt e hw).comp f).comp f) e)
  -- Inside the loop the context is the list of rows and the frame is one row.
  have k := (g.comp f).comp f
  have k₁ : IsPolyTime fun s => succBits (firstFrame (firstFrame (afterFrame s))) := by
    have h := polyEncodeAdd k (polyConst (encodeNat 1))
    simpa only [succBits, decode_encodeNat, Function.comp_apply] using h
  have step := combine Bool.and (polyFrameLt k f) (combine Bool.or (polyNotB (polyFrameLt k₁ f))
    (polyNatEq (((polyFrameAt k₁ f).comp f).comp f) k₁))
  have loop := polyAllF (P := fun ws s => frameLt (firstFrame (firstFrame s)) ws &&
      (!frameLt (succBits (firstFrame (firstFrame s))) ws ||
        decide (decodeNat (firstFrame (firstFrame (frameAt (succBits (firstFrame (firstFrame s)))
          ws))) = decodeNat (succBits (firstFrame (firstFrame s)))))) step hw hw
  have h := combine Bool.and first loop
  convert h using 2 with s
  simp only [indexedRaw, Function.comp_apply]
  rfl

private theorem polySeparatedRaw {w : List Bool → List Bool} (hw : IsPolyTime w) :
    IsPolyTime fun s => separatedRaw (w s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  -- The fields of the first row `firstFrame s` and of the second row `afterFrame s`.
  have rk := (f.comp f).comp f
  have rm := (f.comp f).comp g
  have rt := (f.comp g).comp f
  have rc := (f.comp g).comp g
  have sk := (g.comp f).comp f
  have sm := (g.comp f).comp g
  have st := (g.comp g).comp f
  have sc := (g.comp g).comp g
  have pair := combine Bool.or (polyNatEq rk sk) (combine Bool.and (polyNotB (polyNatEq rt st))
    (combine Bool.or (polyNotB (polyNatEq rm sm)) (combine Bool.or (polyNotB (polyNatLt st rc))
      (polyNotB (polyNatLt rt sc)))))
  have inner := polyAllF (P := fun a b => separated (readRow a) (readRow b))
    (by
      convert pair using 2 with s
      simp only [separated, readRow, Function.comp_apply, ne_eq, ← not_lt, Bool.decide_or,
        Bool.decide_and, decide_not]) g f
  have outer := polyAllF (P := fun ws s => allF (fun a b => separated (readRow a) (readRow b))
    s ws) inner hw hw
  simpa only [separatedRaw] using outer

private theorem polyVerify : IsPolyTime verify := by
  have nat := polyDecodable_nat
  have dRows : PolyDecodable (List Row) := polyDecodable_list (polyDecodable_prod
    (polyDecodable_prod nat nat) (polyDecodable_prod nat nat))
  have dInst : PolyDecodable SingleServerTwoMachinesUnitSetupMaxLatenessInstance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod nat nat))
      (polyDecodable_prod nat nat)
  -- On the encoding of a pair `(x, w)`, read `x` and `w` back from their frames.
  have raw : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp raw
  have hw := polyAfterFrame.comp raw
  have jobs := polyAll2 (P := fitsRaw) polyFitsRaw (hx.comp polyAfterFrame)
    (hx.comp polyFirstFrame) hw
  have any := polyAnyF (P := fun _ _ => true) ((polyConst []).comp polyIsEmpty) (polyConst [])
    (hx.comp polyFirstFrame)
  have body := combine Bool.and (combine Bool.and (combine Bool.and any jobs)
    (polyIndexedRaw hw)) (polySeparatedRaw hw)
  refine polyFromRaw (combine Bool.and (combine Bool.and (dInst _ hx) (dRows _ hw)) body) ?_
  rintro ⟨x, w⟩
  have hpair : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [hpair, verify, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode]

/-! ### A short certificate -/

/-- The due dates and the bound `K⁺` of an instance have at most `|x| + 1` bits on an encoding
`x` of it. -/
private theorem size_fields_le {x : List Bool}
    {i : SingleServerTwoMachinesUnitSetupMaxLatenessInstance} (hx : bitDecode x = some i)
    (j : Fin i.1.length) : (i.1.get j).2.size ≤ x.length + 1 ∧ i.2.1.size ≤ x.length + 1 := by
  -- A binary natural read from a bit string `b` has at most `|b| + 1` bits.
  have hnat {b : List Bool} {v : ℕ} (hb : bitDecode b = some v) : v.size ≤ b.length + 1 := by
    rw [← Option.some.inj hb]
    exact size_decodeNat_le b
  obtain ⟨jobs, K⟩ := i
  obtain ⟨pj, pK, rfl, hjobs, hK⟩ := decoded_pair_parts hx
  obtain ⟨p₁, p₂, rfl, h₁, -⟩ := decoded_pair_parts hK
  have hsum := sum_le_of_decode (fun job : ℕ × ℕ => job.2.size - 1) (fun b job hb => by
    obtain ⟨q₁, q₂, rfl, -, hd⟩ := decoded_pair_parts hb
    have := hnat hd
    simp only [List.length_append, length_delimit]
    omega) hjobs
  have hj := List.le_sum_of_mem (List.mem_map_of_mem (f := fun job : ℕ × ℕ => job.2.size - 1)
    (List.get_mem jobs j))
  have hK' := hnat h₁
  simp only [List.length_append, length_delimit]
  omega

/-- On an encoding `x` of the instance, the rows of a schedule meeting the lateness bound have at
most `|x| (16 |x| + 29)` bits. -/
private theorem length_rowsOf_le {x : List Bool}
    {i : SingleServerTwoMachinesUnitSetupMaxLatenessInstance} (hx : bitDecode x = some i)
    {μ : Fin i.1.length → Fin 2} {t : Fin i.1.length → ℕ}
    (hL : ∀ j, t j + 1 + (i.1.get j).1 + i.2.2 ≤ (i.1.get j).2 + i.2.1) :
    (bitEncode (rowsOf i μ t)).length ≤ x.length * (16 * x.length + 29) := by
  have hn : i.1.length ≤ x.length := decoded_fst_list_length_le hx
  -- Every field of a row has at most `|x| + 2` bits.
  have hrow (j : Fin i.1.length) : (bitEncode (((j : ℕ), (μ j : ℕ)),
      (t j, t j + 1 + (i.1.get j).1))).length ≤ 8 * x.length + 14 := by
    obtain ⟨hd, hK⟩ := size_fields_le hx j
    have hsum : ((i.1.get j).2 + i.2.1).size ≤ x.length + 2 := by
      apply Nat.size_le.mpr
      have h₁ := Nat.size_le.mp hd
      have h₂ := Nat.size_le.mp hK
      rw [pow_succ]
      omega
    have hc := (Nat.size_le_size (show t j + 1 + (i.1.get j).1 ≤ (i.1.get j).2 + i.2.1 by
      have := hL j; omega)).trans hsum
    have ht := (Nat.size_le_size (show t j ≤ (i.1.get j).2 + i.2.1 by
      have := hL j; omega)).trans hsum
    have hk : (j : ℕ).size ≤ x.length :=
      (Nat.size_le.mpr Nat.lt_two_pow_self).trans (j.isLt.trans_le hn).le
    have hm : (μ j : ℕ).size ≤ 1 := Nat.size_le.mpr (by have := (μ j).isLt; omega)
    change (delimit (delimit (bitEncode (j : ℕ)) ++ bitEncode (μ j : ℕ)) ++
      (delimit (bitEncode (t j)) ++ bitEncode (t j + 1 + (i.1.get j).1))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  have hl : (rowsOf i μ t).length ≤ x.length := by simpa [rowsOf] using hn
  calc (bitEncode (rowsOf i μ t)).length
      ≤ (rowsOf i μ t).length * (2 * (8 * x.length + 14) + 1) :=
        length_encode_list_le _ _ fun r hr => by
          obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
          exact hrow j
    _ ≤ x.length * (2 * (8 * x.length + 14) + 1) := Nat.mul_le_mul_right _ hl
    _ = x.length * (16 * x.length + 29) := by ring

/-- **TWO PARALLEL MACHINES WITH A SINGLE SERVER, unit setups, maximum lateness
(`P2;S1|s_i=1|Lmax`) belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem singleServerTwoMachinesUnitSetupMaxLateness_mem_NP :
    singleServerTwoMachinesUnitSetupMaxLatenessDec ∈ Cslib.Complexity.NP := by
  classical
  open Polynomial in
    refine ⟨X * (C 16 * X + C 29), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := SingleServerTwoMachinesUnitSetupMaxLatenessInstance) x with
  | none => simp [singleServerTwoMachinesUnitSetupMaxLatenessDec, hx, verify]
  | some i =>
    simp only [singleServerTwoMachinesUnitSetupMaxLatenessDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hW, μ, t, hS, hL⟩
      refine ⟨bitEncode (rowsOf i μ t), by simpa using length_rowsOf_le hx hL, ?_⟩
      rw [verify_eq hx (bitDecode_bitEncode _)]
      exact check_complete hW hS hL
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Row) w with
      | none => simp [verify, hw] at hv
      | some rs =>
        rw [verify_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesUnitSetupMaxLateness
