/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CapacityRepresentativesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SSVerifierSum
import Mathlib.Algebra.BigOperators.Fin

/-!
# CAPACITY REPRESENTATIVES belongs to NP

A certificate for an instance with sets `S₁, …, S_m`, capacity matrix `M` and bound `K` is a
triple `(t, V, T)`: representatives `t = (t₁, …, t_m)`, an `m × m` table `V` and a number `T`. The
check `check i c` asks that the instance is well formed, that `tₖ ∈ Sₖ` for every `k`, that the
entry of `V` in row `k` and column `l` is `0` when `tₗ = tₖ` and `c(tₖ, tₗ)` otherwise, that the
entries of `V` sum to `T`, and that `K ≤ T`. The sets of a well-formed instance are pairwise
disjoint, so the representatives are distinct and the entries of `V` sum to the capacity
`∑_{k ≠ l} c(tₖ, tₗ)` of `t`.

* `check_iff` says what a passing certificate gives, and `sum_vals` computes the total of the
  table of a list of distinct representatives.
* `verify` is the check on bit strings. It reads the instance and the certificate with the loops
  over frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`checkRaw_eq`), tests that the
  sets are pairwise disjoint and duplicate-free with the frame-multiplicity check
  `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` on the canonical codes of their
  elements, and adds up the table with the SUBSET-SUM verifier
  `Cslib.Complexity.Karp.SSVerify.ssCheck`, every number selected. Numbers are only compared and
  added in binary, so the certificate stays short when the capacities are large.
* `capacityRepresentatives_mem_NP`: CAPACITY REPRESENTATIVES belongs to NP.

The layout of the proof (a check on decoded data, `checkRaw_eq`, `verify` with
`verify_of_decode`, `verify_of_decode_none_left`, `verify_of_decode_none_right`, `polyCheckRaw` and
`polyVerify`) is adapted from `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, whose
private `size_decodeNat_le` is copied here. `natStep`, `natFinish`, `scan_nat_aux`, `scan_nat` and
`unframeBits_frames` are copies of the private declarations of the same names in
`CSLibExt.Complexity.NPComplete.KAnonymityMemNP`; `list_parts` is adapted from the private
`blocks_of_decode` of `CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`; and
`length_encode_list_le` follows the proof of
`Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CapacityRepresentatives

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan unframeBits polyScan polyBlocks polyPair
  polyAppend polyDelimit blocks_frame unframeBits_encode)
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMap frameMarks polyFrameMap frameMap_frames
  frameMarks_frames)
open Cslib.Complexity.PolynomialEncoding.FrameCount (countCheck isPolyTime_countCheck)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The certificate: the representatives, the table of their capacities and its total. -/
private abbrev Certificate := List ℕ × List (List ℕ) × ℕ

/-- The table of capacities between the representatives `t`: the row of `a` holds, at `b`, the
entry `0` when `b = a` and `c(a, b)` otherwise. -/
private def vals (i : CapacityRepresentativesInstance) (t : List ℕ) : List (List ℕ) :=
  t.map fun a => t.map fun b => if b = a then 0 else capacity i a b

/-- The check of a certificate `(t, V, T)` against a decoded instance `(S, M, K)`. -/
private def check (i : CapacityRepresentativesInstance) (c : Certificate) : Bool :=
  (i.2.1.all fun r => decide (r.length = i.2.1.length)) &&
    (i.1.all fun s => s.all fun x => decide (x < i.2.1.length)) &&
    decide i.1.flatten.Nodup && decide (0 < i.2.2) &&
    (decide (c.1.length = i.1.length) &&
      (c.1.zip i.1).all fun p => p.2.any fun z => decide (z = p.1)) &&
    (decide (c.2.1.length = c.1.length) && (c.2.1.zip c.1).all fun p =>
      decide (p.1.length = c.1.length) && (p.1.zip c.1).all fun q =>
        decide (q.1 = if q.2 = p.2 then 0 else capacity i p.2 q.2)) &&
    decide (c.2.1.flatten.sum = c.2.2) && !decide (c.2.2 < i.2.2)

-- A Boolean comparison, position by position, of a list `ys` with the image of `xs` under `g`.
private theorem zip_all_eq_iff {X Y : Type} [DecidableEq Y] (xs : List X) (ys : List Y)
    (g : X → Y) :
    (decide (ys.length = xs.length) && (ys.zip xs).all fun p => decide (p.1 = g p.2)) = true ↔
      ys = xs.map g := by
  have he : ys = xs.map g ↔ List.Forall₂ (fun y x => y = g x) ys xs := by
    rw [← List.forall₂_map_right_iff (R := fun y z => y = z), List.forall₂_eq_eq_eq]
  rw [he, List.forall₂_iff_zip]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall]

/-- **What a passing certificate gives.** The instance is well formed, each representative lies
in its set, the table is the table of capacities between the representatives, `T` is its total,
and `K ≤ T`. -/
private theorem check_iff (i : CapacityRepresentativesInstance) (c : Certificate) :
    check i c = true ↔ WellFormed i ∧ List.Forall₂ (fun a s => a ∈ s) c.1 i.1 ∧
      c.2.1 = vals i c.1 ∧ c.2.1.flatten.sum = c.2.2 ∧ i.2.2 ≤ c.2.2 := by
  obtain ⟨S, M, K⟩ := i
  obtain ⟨t, V, T⟩ := c
  have hrep : (decide (t.length = S.length) &&
      (t.zip S).all fun p => p.2.any fun z => decide (z = p.1)) = true ↔
        List.Forall₂ (fun a s => a ∈ s) t S := by
    rw [List.forall₂_iff_zip]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
      Prod.forall, exists_eq_right]
  have hrow (a : ℕ) (r : List ℕ) : (decide (r.length = t.length) && (r.zip t).all fun q =>
      decide (q.1 = if q.2 = a then 0 else capacity (S, M, K) a q.2)) =
        decide (r = t.map fun b => if b = a then 0 else capacity (S, M, K) a b) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact zip_all_eq_iff t r fun b => if b = a then 0 else capacity (S, M, K) a b
  have hvals : (decide (V.length = t.length) && (V.zip t).all fun p =>
      decide (p.1.length = t.length) && (p.1.zip t).all fun q =>
        decide (q.1 = if q.2 = p.2 then 0 else capacity (S, M, K) p.2 q.2)) = true ↔
          V = vals (S, M, K) t := by
    simp only [hrow]
    exact zip_all_eq_iff t V fun a => t.map fun b => if b = a then 0 else capacity (S, M, K) a b
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    decide_eq_true_eq, List.all_eq_true] at hrep hvals ⊢
  rw [hrep, hvals]
  simp only [WellFormed]
  tauto

/-- In a well-formed instance, the representatives of different sets are different. -/
private theorem nodup_of_forall₂ {t : List ℕ} {S : List (List ℕ)} (hS : S.flatten.Nodup)
    (ht : List.Forall₂ (fun a s => a ∈ s) t S) : t.Nodup := by
  have hd := List.pairwise_iff_getElem.mp (List.nodup_flatten.mp hS).2
  have hl := ht.length_eq
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro k l hk hl' hkl heq
  have h₁ := ht.get hk (hl ▸ hk)
  have h₂ := ht.get hl' (hl ▸ hl')
  simp only [List.get_eq_getElem] at h₁ h₂
  rw [heq] at h₁
  exact hd k l _ _ hkl h₁ h₂

/-- **The total of the table.** For distinct representatives `t`, the entries of the table of
capacities between them sum to `∑_{k ≠ l} c(tₖ, tₗ)`. -/
private theorem sum_vals (i : CapacityRepresentativesInstance) {t : List ℕ} (ht : t.Nodup) :
    (vals i t).flatten.sum = ∑ k ∈ Finset.range t.length,
      ∑ l ∈ (Finset.range t.length).filter (· ≠ k), capacity i (t.getD k 0) (t.getD l 0) := by
  rw [List.sum_flatten, vals, List.map_map, ← Fin.sum_univ_fun_getElem, Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Function.comp_apply, ← Fin.sum_univ_fun_getElem, Finset.sum_filter, Finset.sum_range]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [List.getD_eq_getElem _ _ k.2, List.getD_eq_getElem _ _ l.2]
  simp only [ht.getElem_inj_iff]
  by_cases hlk : (l : ℕ) = k <;> simp [hlk]

/-! ### Glue on raw bit strings

Sibling NP-membership proofs carry the same private glue: the scan that makes a binary payload
canonical, and the parts of a decoded list. -/

-- The scan that copies a payload and appends `true` after a final `false`. `natStep`,
-- `natFinish`, `scan_nat_aux` and `scan_nat` are copies of the private declarations of the same
-- names in `KAnonymityMemNP.lean`.
private def natStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

private def natFinish (q : Option Bool) : List Bool := if q = some false then [true] else []

private theorem scan_nat_aux (p : List Bool) (q : Option Bool) :
    scan natStep natFinish q p = p ++ natFinish (p.getLast?.or q) := by
  induction p generalizing q with
  | nil => rfl
  | cons b p ih =>
    simp only [scan, natStep, ih, List.cons_append]
    cases p <;> simp [List.getLast?_cons]

-- The scan makes a payload canonical.
private theorem scan_nat (p : List Bool) : scan natStep natFinish none p = normalizeNat p := by
  rw [scan_nat_aux, normalizeNat]
  cases h : p.getLast? with
  | none => simp [natFinish]
  | some b => cases b <;> simp [natFinish]

/-- The canonical codes of the payloads of a sequence of frames, framed again. -/
private def normFrames : List Bool → List Bool := frameMap natStep natFinish none

-- A decoded list is the concatenation of the frames of raw payloads, one per element. Adapted
-- from the private `blocks_of_decode` of `FrameLoop.lean`.
private theorem list_parts {α : Type} [BitstringEncoding α] {r : List Bool} {as : List α}
    (h : bitDecode r = some as) :
    ∃ ps : List (List Bool), r = (ps.map delimit).flatten ∧
      List.Forall₂ (fun p a => bitDecode p = some a) ps as := by
  change (undelimitBlocks r).bind (List.mapM bitDecode) = some as at h
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨ps, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hps,
    List.mapM_eq_some_iff_forall₂.mp hm⟩

-- Removing one level of frames from a sequence of frames concatenates their payloads. Copy of the
-- private lemma `unframeBits_frames` of `KAnonymityMemNP.lean`.
private theorem unframeBits_frames (ps : List (List Bool)) :
    unframeBits (ps.map delimit).flatten = ps.flatten := by
  induction ps with
  | nil => simp [unframeBits]
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons]
    unfold unframeBits at ih ⊢
    rw [blocks_frame, ih]
    simp

/-! ### Entries of decoded lists of lists -/

-- Removing one level of frames from a decoded list of lists of numbers leaves the frames of the
-- raw payloads of its entries.
private theorem unframe_lists {r : List Bool} {L : List (List ℕ)} (h : bitDecode r = some L) :
    ∃ qs : List (List Bool), unframeBits r = (qs.map delimit).flatten ∧
      List.Forall₂ (fun q a => decodeNat q = a) qs L.flatten := by
  obtain ⟨ps, rfl, hps⟩ := list_parts h
  rw [unframeBits_frames]
  clear h
  induction hps with
  | nil => exact ⟨[], rfl, List.Forall₂.nil⟩
  | @cons p row ps L' hp _ ih =>
    obtain ⟨qs₁, rfl, h₁⟩ := list_parts hp
    obtain ⟨qs₂, h₂e, h₂⟩ := ih
    refine ⟨qs₁ ++ qs₂, by simp [h₂e], ?_⟩
    rw [List.flatten_cons]
    exact List.rel_append (h₁.imp fun _ _ h => Option.some.inj h) h₂

-- The canonical codes of the entries of a decoded list of lists of numbers, framed.
private theorem normFrames_unframe {r : List Bool} {L : List (List ℕ)}
    (h : bitDecode r = some L) :
    normFrames (unframeBits r) = (L.flatten.map fun a => delimit (encodeNat a)).flatten := by
  obtain ⟨qs, hq, hf⟩ := unframe_lists h
  rw [hq, normFrames, frameMap_frames]
  congr 1
  clear hq
  generalize L.flatten = es at hf ⊢
  induction hf with
  | nil => rfl
  | cons ha _ ih =>
    simp only [List.map_cons, scan_nat, normalizeNat_eq_encode_decode] at ih ⊢
    rw [ha, ih]

-- One `true` per entry of a decoded list of lists.
private theorem frameMarks_unframe {r : List Bool} {L : List (List ℕ)}
    (h : bitDecode r = some L) :
    frameMarks (unframeBits r) = List.replicate L.flatten.length true := by
  obtain ⟨qs, hq, hf⟩ := unframe_lists h
  rw [hq, frameMarks_frames, hf.length_eq]

-- The frame-multiplicity check on the canonical codes of the entries of a decoded list of lists
-- says that the entries are pairwise distinct.
private theorem countCheck_sets {r : List Bool} {L : List (List ℕ)} (h : bitDecode r = some L) :
    countCheck false (normFrames (unframeBits r)) [true, true] = decide L.flatten.Nodup := by
  have hinj : Function.Injective encodeNat := Function.LeftInverse.injective decode_encodeNat
  have hm : (L.flatten.map fun a => delimit (encodeNat a)) =
      (L.flatten.map encodeNat).map delimit := by
    simp [List.map_map, Function.comp_def]
  rw [normFrames_unframe h, hm, countCheck, undelimitBlocks_flatten_delimit, Bool.eq_iff_iff,
    decide_eq_true_iff, ← List.nodup_map_iff hinj, List.nodup_iff_count_eq_one]
  simp only [List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not, List.length_cons,
    List.length_nil, not_le]
  refine forall₂_congr fun s hs => ?_
  have := List.count_pos_iff.mpr hs
  omega

-- The SUBSET-SUM verifier, all numbers selected, on the total `p` and the canonical codes of the
-- entries of a decoded list of lists: the entries sum to `p`.
private theorem ssCheck_values {r p : List Bool} {L : List (List ℕ)} (h : bitDecode r = some L) :
    Cslib.Complexity.Karp.SSVerify.ssCheck (delimit (normalizeNat p) ++ normFrames (unframeBits r))
      (frameMarks (unframeBits r)) = decide (L.flatten.sum = decodeNat p) := by
  have he : delimit (normalizeNat p) ++ normFrames (unframeBits r) =
      Cslib.Complexity.Karp.encodeSS L.flatten (decodeNat p) := by
    rw [normFrames_unframe h, normalizeNat_eq_encode_decode, Cslib.Complexity.Karp.encodeSS,
      List.flatMap_def]
  rw [he, frameMarks_unframe h, Bool.eq_iff_iff, Cslib.Complexity.Karp.SSVerify.ssCheck_encode,
    Cslib.Complexity.SSVerifierSum.pick_all _ _ le_rfl, decide_eq_true_iff]

-- Past the last frame of a decoded list, the frame at a binary index is empty.
private theorem frameAt_eq_nil {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) {j : List Bool} (hj : as.length ≤ decodeNat j) :
    frameAt j x = [] := by
  obtain ⟨ps, rfl, hps⟩ := list_parts h
  simp only [frameAt, undelimitBlocks_flatten_delimit]
  exact List.getD_eq_default _ _ (hps.length_eq ▸ hj)

-- The entry of a decoded matrix at two binary indices, `0` outside the matrix.
private theorem decodeNat_frameAt {r : List Bool} {M : List (List ℕ)} (h : bitDecode r = some M)
    (a b : List Bool) :
    decodeNat (frameAt b (frameAt a r)) = (M.getD (decodeNat a) []).getD (decodeNat b) 0 := by
  rcases lt_or_ge (decodeNat a) M.length with ha | ha
  · have hr := frameAt_decode h ha
    rw [List.getD_eq_getElem _ _ ha]
    rcases lt_or_ge (decodeNat b) M[decodeNat a].length with hb | hb
    · rw [List.getD_eq_getElem _ _ hb]
      exact Option.some.inj (frameAt_decode hr hb)
    · rw [List.getD_eq_default _ _ hb, frameAt_eq_nil hr hb]
      rfl
  · rw [List.getD_eq_default _ _ ha, frameAt_eq_nil h ha]
    rfl

/-! ### The check on raw bit strings -/

/-- A row `r` of the matrix, read on `delimit M ++ r`: it has as many entries as `M` has rows. -/
private def rowLenRaw (M r : List Bool) : Bool := all2 (fun _ _ _ => true) [] r M

/-- A set `s`, read on `delimit M ++ s`: its elements are below the number of rows of `M`. -/
private def setRaw (M s : List Bool) : Bool := allF (fun M x => frameLt x M) M s

/-- A representative `a` lying in the set `s`, read on `delimit c ++ delimit a ++ s`. -/
private def repRaw (_ a s : List Bool) : Bool :=
  anyF (fun a z => decide (decodeNat z = decodeNat a)) a s

/-- An entry `v` of the table, in the row of the representative `a` and the column of the
representative `b`, read on `delimit (delimit M ++ a) ++ delimit v ++ b`: it is `0` when `b = a`
and the entry of `M` in row `a` and column `b` otherwise. -/
private def entryRaw (c v b : List Bool) : Bool :=
  decide (decodeNat v = decodeNat (if decide (decodeNat b = decodeNat (afterFrame c)) then []
    else frameAt b (frameAt (afterFrame c) (firstFrame c))))

/-- The row `V` of the table for the representative `a`, read on
`delimit (delimit M ++ t) ++ delimit V ++ a`, against all the representatives `t`. -/
private def rowRaw (c V a : List Bool) : Bool :=
  all2 entryRaw (delimit (firstFrame c) ++ a) V (afterFrame c)

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF rowLenRaw (firstFrame (afterFrame x)) (firstFrame (afterFrame x)) &&
    allF setRaw (firstFrame (afterFrame x)) (firstFrame x) &&
    countCheck false (normFrames (unframeBits (firstFrame x))) [true, true] &&
    decide (0 < decodeNat (afterFrame (afterFrame x))) &&
    all2 repRaw [] (firstFrame w) (firstFrame x) &&
    all2 rowRaw (delimit (firstFrame (afterFrame x)) ++ firstFrame w) (firstFrame (afterFrame w))
      (firstFrame w) &&
    Cslib.Complexity.Karp.SSVerify.ssCheck (delimit (normalizeNat (afterFrame (afterFrame w))) ++
        normFrames (unframeBits (firstFrame (afterFrame w))))
      (frameMarks (unframeBits (firstFrame (afterFrame w)))) &&
    !decide (decodeNat (afterFrame (afterFrame w)) < decodeNat (afterFrame (afterFrame x)))

/-- **The verifier.** The instance and the certificate decode, and the check passes. Adapted from
the private `verify` of `ConjunctiveBooleanQueryMemNP.lean`. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := CapacityRepresentativesInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem rowLenRaw_eq {Mb r : List Bool} {M : List (List ℕ)} {row : List ℕ}
    (hM : bitDecode Mb = some M) (hr : bitDecode r = some row) :
    rowLenRaw Mb r = decide (row.length = M.length) := by
  rw [rowLenRaw, all2_decode (Q := fun _ _ => true) hr hM fun _ _ _ _ _ _ => rfl]
  simp

private theorem setRaw_eq {Mb s : List Bool} {M : List (List ℕ)} {set : List ℕ}
    (hM : bitDecode Mb = some M) (hs : bitDecode s = some set) :
    setRaw Mb s = set.all fun x => decide (x < M.length) := by
  rw [setRaw, allF_decode hs]
  intro b x hb
  rw [frameLt_decode hM, show decodeNat b = x from Option.some.inj hb]

private theorem repRaw_eq {c a s : List Bool} {x : ℕ} {set : List ℕ}
    (ha : bitDecode (α := ℕ) a = some x) (hs : bitDecode s = some set) :
    repRaw c a s = set.any fun z => decide (z = x) := by
  rw [repRaw, anyF_decode hs]
  intro b z hb
  rw [show decodeNat b = z from Option.some.inj hb, show decodeNat a = x from Option.some.inj ha]

private theorem entryRaw_eq {Mb a v b : List Bool} {i : CapacityRepresentativesInstance}
    {x y e : ℕ} (hM : bitDecode Mb = some i.2.1) (ha : bitDecode (α := ℕ) a = some x)
    (hv : bitDecode (α := ℕ) v = some e) (hb : bitDecode (α := ℕ) b = some y) :
    entryRaw (delimit Mb ++ a) v b = decide (e = if y = x then 0 else capacity i x y) := by
  have ex : decodeNat a = x := Option.some.inj ha
  have ey : decodeNat b = y := Option.some.inj hb
  have ee : decodeNat v = e := Option.some.inj hv
  have h0 : decodeNat [] = 0 := rfl
  simp only [entryRaw, firstFrame_delimit, afterFrame_delimit, ex, ey, ee]
  by_cases hyx : y = x
  · simp [hyx, h0]
  · simp [hyx, capacity, decodeNat_frameAt hM, ex, ey]

private theorem rowRaw_eq {Mb tb r a : List Bool} {i : CapacityRepresentativesInstance}
    {t row : List ℕ} {x : ℕ} (hM : bitDecode Mb = some i.2.1) (ht : bitDecode tb = some t)
    (hr : bitDecode r = some row) (ha : bitDecode (α := ℕ) a = some x) :
    rowRaw (delimit Mb ++ tb) r a = (decide (row.length = t.length) && (row.zip t).all fun q =>
      decide (q.1 = if q.2 = x then 0 else capacity i x q.2)) := by
  rw [rowRaw, firstFrame_delimit, afterFrame_delimit]
  exact all2_decode hr ht fun v b e y hv hb => entryRaw_eq hM ha hv hb

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : CapacityRepresentativesInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨S, M, K⟩ := i
  obtain ⟨t, V, T⟩ := c
  obtain ⟨hS, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hM, hK⟩ := decode_pair_fields hx₁
  obtain ⟨ht, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hV, hT⟩ := decode_pair_fields hw₁
  have eK : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hK
  have eT : decodeNat (afterFrame (afterFrame w)) = T := Option.some.inj hT
  rw [checkRaw, check, allF_decode hM fun r row hr => rowLenRaw_eq hM hr,
    allF_decode hS fun s set hs => setRaw_eq hM hs, countCheck_sets hS, eK,
    all2_decode ht hS fun a s x set ha hs => repRaw_eq ha hs,
    all2_decode hV ht fun r a row x hr ha => rowRaw_eq (i := (S, M, K)) hM ht hr ha,
    ssCheck_values hV, eT]

-- `verify_of_decode`, `verify_of_decode_none_left` and `verify_of_decode_none_right` are adapted
-- from the private lemmas of the same names in `ConjunctiveBooleanQueryMemNP.lean`.
private theorem verify_of_decode {x w : List Bool} {i : CapacityRepresentativesInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := CapacityRepresentativesInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

-- Adapted from the private `polyCheckRaw` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hN : IsPolyTime normFrames := polyFrameMap _ _ _
  have hMk : IsPolyTime frameMarks := polyScan _ _ _
  have hNat := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hTrue : IsPolyTime fun _ : List Bool => true := polyHead (polyConst [true])
  have hRowLen : IsPolyTime fun s => rowLenRaw (firstFrame s) (afterFrame s) :=
    polyAll2 (P := fun _ _ _ => true) hTrue (polyConst []) hA hF
  have hSet : IsPolyTime fun s => setRaw (firstFrame s) (afterFrame s) :=
    polyAllF (P := fun M x => frameLt x M) (polyFrameLt hA hF) hF hA
  have hRep : IsPolyTime fun s =>
      repRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyAnyF (P := fun a z => decide (decodeNat z = decodeNat a)) (polyNatEq hA hF) (hA.comp hF)
      (hA.comp hA)
  have hEntry : IsPolyTime fun s =>
      entryRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyNatEq (hA.comp hF) (polyIte (polyNatEq (hA.comp hA) (hF.comp hA)) (polyConst [])
      (polyFrameAt (hA.comp hA) (polyFrameAt (hF.comp hA) (hF.comp hF))))
  have hRow : IsPolyTime fun s =>
      rowRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyAll2 hEntry (polyPack (hF.comp hF) (hA.comp hA)) (hA.comp hF) (hF.comp hA)
  have hS := hX.comp hF
  have hM := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have ht := hW.comp hF
  have hV := (hW.comp hA).comp hF
  have hT := (hW.comp hA).comp hA
  have c₁ := polyAllF hRowLen hM hM
  have c₂ := polyAllF hSet hM hS
  have c₃ := (polyPair ((hS.comp hu).comp hN) (polyConst [true, true])).comp
    (isPolyTime_countCheck false)
  have c₄ := polyNatLt (polyConst []) hK
  have c₅ := polyAll2 hRep (polyConst []) ht hS
  have c₆ := polyAll2 hRow (polyPack hM ht) hV ht
  have c₇ := (polyPair (polyAppend ((hT.comp hNat).comp polyDelimit) ((hV.comp hu).comp hN))
    ((hV.comp hu).comp hMk)).comp Cslib.Complexity.Karp.isPolyTime_ssCheck
  have c₈ := polyNotB (polyNatLt hT hK)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and c₁ c₂) c₃) c₄) c₅) c₆) c₇) c₈

-- Adapted from the private `polyVerify` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hL : PolyDecodable (List (List ℕ)) :=
    polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have hinst : PolyDecodable CapacityRepresentativesInstance :=
    polyDecodable_prod hL (polyDecodable_prod hL polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod hL polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### The certificate is short -/

-- A number decoded from a payload has a binary code at most one bit longer than the payload.
-- Copy of the private lemma `size_decodeNat_le` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

-- Every entry of a decoded matrix has a binary code at most one bit longer than the raw matrix.
private theorem size_entry_le {r : List Bool} {M : List (List ℕ)} (h : bitDecode r = some M)
    {row : List ℕ} (hrow : row ∈ M) {e : ℕ} (he : e ∈ row) : e.size ≤ r.length + 1 := by
  have hin (b : List Bool) (row : List ℕ) (hb : bitDecode b = some row) :
      (row.map fun e => e.size - 1).sum ≤ b.length :=
    sum_le_of_decode _ (fun q e hq => by
      have := size_decodeNat_le q
      rw [show decodeNat q = e from Option.some.inj hq] at this
      omega) hb
  have hout := sum_le_of_decode _ hin h
  have h₁ := List.le_sum_of_mem (List.mem_map_of_mem (f := fun e => e.size - 1) he)
  have h₂ := List.le_sum_of_mem
    (List.mem_map_of_mem (f := fun row => (row.map fun e => e.size - 1).sum) hrow)
  omega

-- Every capacity of a decoded instance has a binary code at most one bit longer than the raw
-- matrix.
private theorem size_capacity_le {r : List Bool} {i : CapacityRepresentativesInstance}
    (h : bitDecode r = some i.2.1) (a b : ℕ) : (capacity i a b).size ≤ r.length + 1 := by
  unfold capacity
  rcases lt_or_ge a i.2.1.length with ha | ha
  · rw [List.getD_eq_getElem _ _ ha]
    rcases lt_or_ge b i.2.1[a].length with hb | hb
    · rw [List.getD_eq_getElem _ _ hb]
      exact size_entry_le h (List.getElem_mem ha) (List.getElem_mem hb)
    · rw [List.getD_eq_default _ _ hb]
      simp
  · rw [List.getD_eq_default _ _ ha]
    simp

-- A list whose entries have codes of at most `B` bits has a code of at most `|L| (2B + 1)` bits.
-- The proof of `list_nat_encode_length_le` of `PolynomialEncoding/Bounds.lean`, for any entries.
private theorem length_encode_list_le {α : Type} [BitstringEncoding α] (L : List α) (B : ℕ)
    (h : ∀ a ∈ L, (bitEncode a).length ≤ B) : (bitEncode L).length ≤ L.length * (2 * B + 1) := by
  induction L with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul]
    rfl
  | cons a L ih =>
    have ha := h a (by simp)
    have hL := ih fun b hb => h b (by simp [hb])
    change (delimit (bitEncode a) ++ bitEncode L).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

/-- **The certificate is short.** For a well-formed instance with an encoding `x` and
representatives `t` of its sets, the certificate `(t, V, T)` with the table `V` of capacities
between the representatives and its total `T` is at most `8 (|x| + 1)³` bits long. -/
private theorem length_cert_le {x : List Bool} {i : CapacityRepresentativesInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) {t : List ℕ}
    (ht : List.Forall₂ (fun a s => a ∈ s) t i.1) :
    (bitEncode ((t, vals i t, (vals i t).flatten.sum) : Certificate)).length ≤
      8 * (x.length + 1) ^ 3 := by
  obtain ⟨S, M, K⟩ := i
  obtain ⟨Sb, r, rfl, -, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Mb, Kb, rfl, hM, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr
  set n := (delimit Sb ++ (delimit Mb ++ Kb)).length with hn
  have hMb : Mb.length + 1 ≤ n := by
    simp only [hn, List.length_append, length_delimit]
    omega
  have hm : t.length ≤ n :=
    ht.length_eq ▸ Cslib.Complexity.PolynomialEncoding.decoded_fst_list_length_le hx
  have hN : M.length ≤ n := Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
  -- the representatives lie below the number of rows
  have hlt : ∀ a ∈ t, a < n := by
    intro a ha
    have ht' : List.Forall₂ (fun a s => a ∈ s) t S := ht
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    have hkS : k < S.length := ht'.length_eq ▸ hk
    have hmem : t[k] ∈ S[k] := by simpa using ht'.get hk hkS
    exact (hw.2.1 _ (List.getElem_mem hkS) _ hmem).trans_le hN
  have h₁ := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le t n hm hlt
  -- the capacities have at most `n` bits
  have hcap : ∀ a b, (capacity (S, M, K) a b).size ≤ n := fun a b =>
    (size_capacity_le (i := (S, M, K)) hM a b).trans hMb
  have hent : ∀ row ∈ vals (S, M, K) t, ∀ e ∈ row, e.size ≤ n := by
    intro row hrow e he
    simp only [vals, List.mem_map] at hrow
    obtain ⟨a, -, rfl⟩ := hrow
    simp only [List.mem_map] at he
    obtain ⟨b, -, rfl⟩ := he
    split
    · simp
    · exact hcap a b
  have hrow : ∀ row ∈ vals (S, M, K) t, (bitEncode row).length ≤ t.length * (2 * n + 1) := by
    intro row hr'
    have hlen : row.length = t.length := by
      simp only [vals, List.mem_map] at hr'
      obtain ⟨a, -, rfl⟩ := hr'
      simp
    rw [← hlen]
    exact Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le row n (hent row hr')
  have h₂ := length_encode_list_le _ _ hrow
  have hvl : (vals (S, M, K) t).length = t.length := by simp [vals]
  rw [hvl] at h₂
  -- the total has at most `3n` bits
  have hsum : (vals (S, M, K) t).flatten.sum ≤ (t.length * t.length) * 2 ^ n := by
    have hle : ∀ e ∈ (vals (S, M, K) t).flatten, e ≤ 2 ^ n := by
      intro e he
      obtain ⟨row, hrow', he'⟩ := List.mem_flatten.mp he
      exact (Nat.size_le.mp (hent row hrow' e he')).le
    have hfl : (vals (S, M, K) t).flatten.length = t.length * t.length := by
      simp [vals, List.length_flatten, List.map_map, Function.comp_def, List.sum_replicate]
    calc _ ≤ (vals (S, M, K) t).flatten.length • 2 ^ n := List.sum_le_length_nsmul _ _ hle
      _ = _ := by rw [hfl, smul_eq_mul]
  have hpow : t.length * t.length * 2 ^ n < 2 ^ (3 * n) := by
    have hmn : t.length < 2 ^ n := hm.trans_lt Nat.lt_two_pow_self
    have h2 : t.length * t.length < 2 ^ n * 2 ^ n := Nat.mul_lt_mul'' hmn hmn
    calc t.length * t.length * 2 ^ n < 2 ^ n * 2 ^ n * 2 ^ n :=
          Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos n)
      _ = 2 ^ (3 * n) := by rw [← pow_add, ← pow_add]; ring_nf
  have h₃ : ((vals (S, M, K) t).flatten.sum).size ≤ 3 * n := Nat.size_le.mpr (hsum.trans_lt hpow)
  change (delimit (bitEncode t) ++ (delimit (bitEncode (vals (S, M, K) t)) ++
    bitEncode (vals (S, M, K) t).flatten.sum)).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have hm' : t.length * (2 * (t.length * (2 * n + 1)) + 1) ≤ n * (2 * (n * (2 * n + 1)) + 1) :=
    Nat.mul_le_mul hm (by nlinarith)
  nlinarith

/-- **CAPACITY REPRESENTATIVES belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem capacityRepresentatives_mem_NP :
    capacityRepresentativesDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 8 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  cases hx : bitDecode (α := CapacityRepresentativesInstance) x with
  | none =>
    simp [capacityRepresentativesDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [capacityRepresentativesDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, t, ht, hK⟩
      refine ⟨bitEncode ((t, vals i t, (vals i t).flatten.sum) : Certificate),
        by exact_mod_cast length_cert_le hx hw ht, ?_⟩
      rw [verify_of_decode hx (bitDecode_bitEncode _), check_iff]
      refine ⟨hw, ht, rfl, rfl, ?_⟩
      rw [sum_vals i (nodup_of_forall₂ hw.2.2.1 ht), ht.length_eq]
      exact hK
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some c =>
        rw [verify_of_decode hx hw, check_iff] at hv
        obtain ⟨hwf, ht, hV, hT, hK⟩ := hv
        refine ⟨hwf, c.1, ht, ?_⟩
        rw [← ht.length_eq, ← sum_vals i (nodup_of_forall₂ hwf.2.2.1 ht), ← hV, hT]
        exact hK

end MetaMathlibExt.Complexity.NPComplete.CapacityRepresentatives
