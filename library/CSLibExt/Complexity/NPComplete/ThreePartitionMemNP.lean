/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# 3-PARTITION belongs to NP

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), 3-PARTITION (strongly NP-
complete).
-/
module

public import CSLibExt.Complexity.NPComplete.ThreePartitionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# 3-PARTITION belongs to NP

A certificate for an instance `(a, B)` with `N` numbers gives each number a label, and for each
number the mask of the `N` numbers that carry its label. The check asks that there are `N` labels
and `N` masks, that the `j`-th mask marks exactly the numbers whose label is the `j`-th label, and
that every mask selects exactly three numbers whose sum is `B`. The last two conditions are
SUBSET-SUM checks (`Cslib.Complexity.Karp.SSVerify.ssCheck`), on the numbers with target `B` and on
a list of `N` ones with target `3`. The classes of equal labels then split the numbers into triples
summing to `B`, so `N` is three times the number of labels, and numbering the labels gives the
assignment of `ThreePartitionFeasible`. Labels and masks are only compared and counted, never
enumerated.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed feasible instance,
  and a well-formed feasible instance passes the certificate built from its assignment, which has
  at most `10 (|x| + 1)²` bits on an encoding `x` (`length_certificateOf_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` and the polynomial-time SUBSET-SUM
  verifier `Cslib.Complexity.Karp.isPolyTime_ssCheck` (`polyVerify`); `checkRaw_eq` relates it
  to `check`.
* `threePartition_mem_NP`: 3-PARTITION belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThreePartition

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.Karp (encodeSS)
open Cslib.Complexity.Karp.SSVerify (pick ssCheck)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The certificate: a label for each number, and for each number a mask of the numbers. -/
private abbrev Certificate := List ℕ × List (List Bool)

/-- The check of a certificate `(g, M)` against an instance `(a, B)`: there are as many labels as
numbers and as many masks as labels, and each mask `m`, paired with the label `l` at its position,
selects numbers summing to `B`, selects three numbers, and marks exactly the numbers labelled
`l`. -/
private def check (i : ThreePartitionInstance) (c : Certificate) : Bool :=
  decide (i.1.length = c.1.length) &&
    (decide (c.1.length = c.2.length) && (c.1.zip c.2).all fun p =>
      ((pick i.1 p.2).sum == i.2) && ((pick (List.replicate i.1.length 1) p.2).sum == 3) &&
        (decide (c.1.length = p.2.length) &&
          (c.1.zip p.2).all fun q => q.2 == decide (q.1 = p.1)))

/-- The sum that a mask selects, written over positions. -/
private theorem sum_pick (as : List ℕ) (w : List Bool) :
    (pick as w).sum =
      ∑ k ∈ Finset.range as.length, if w.getD k false = true then as.getD k 0 else 0 := by
  induction as generalizing w with
  | nil => simp [pick]
  | cons a as ih =>
    rw [Cslib.Complexity.Karp.SSVerify.sum_pick_cons, ih, List.length_cons,
      Finset.sum_range_succ', add_comm]
    cases w with
    | nil => simp
    | cons b w => simp

/-- The positions below `N` that a predicate selects, counted on lists and on finite sets. -/
private theorem length_filter_range (N : ℕ) (p : ℕ → Bool) :
    ((List.range N).filter p).length = ((Finset.range N).filter fun k => p k = true).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter p), List.toFinset_filter,
    List.toFinset_range]

/-- The mask of the labels equal to `l`, read at a position below the number of labels. -/
private theorem getD_labelMask (g : List ℕ) (l : ℕ) {k : ℕ} (hk : k < g.length) :
    (g.map fun k' => decide (k' = l)).getD k false = decide (g.getD k 0 = l) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ hk,
    List.getElem_map]

/-- The sum that the mask of the label `l` selects. -/
private theorem sum_pick_labelMask (as g : List ℕ) (l : ℕ) (h : as.length = g.length) :
    (pick as (g.map fun k => decide (k = l))).sum =
      ∑ k ∈ (Finset.range as.length).filter (fun k => g.getD k 0 = l), as.getD k 0 := by
  rw [sum_pick, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [getD_labelMask g l (by rw [← h]; exact Finset.mem_range.mp hk)]
  simp

/-- The number of entries that the mask of the label `l` selects. -/
private theorem count_pick_labelMask (g : List ℕ) (l : ℕ) :
    (pick (List.replicate g.length 1) (g.map fun k => decide (k = l))).sum =
      ((Finset.range g.length).filter (fun k => g.getD k 0 = l)).card := by
  rw [sum_pick_labelMask _ g l (by simp), List.length_replicate, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < g.length := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
  rw [List.getD_eq_getElem _ _ (by simpa using hk'), List.getElem_replicate]

/-- A mask that agrees, position by position, with whether the labels equal `l` is the mask of
the label `l`. -/
private theorem eq_labelMask {g : List ℕ} {l : ℕ} {m : List Bool} (hlen : g.length = m.length)
    (h : ∀ q ∈ g.zip m, q.2 = decide (q.1 = l)) : m = g.map fun k => decide (k = l) := by
  refine List.ext_getElem (by simp [hlen]) fun k hk₁ hk₂ => ?_
  have hk : k < g.length := by rw [hlen]; exact hk₁
  have hz : k < (g.zip m).length := by simp [hk, hk₁]
  have hmem : (g[k], m[k]) ∈ g.zip m := by
    have := List.getElem_mem hz
    rwa [List.getElem_zip] at this
  simpa using h _ hmem

/-- **Soundness.** A passing certificate gives a well-formed feasible instance. -/
private theorem check_sound {i : ThreePartitionInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ ThreePartitionFeasible i := by
  obtain ⟨a, B⟩ := i
  obtain ⟨g, ms⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨hag, hgm, hall⟩ := h
  -- The positions with a given label, and what the mask at a position says about its label.
  let fib : ℕ → Finset ℕ := fun l => (Finset.range a.length).filter fun k => g.getD k 0 = l
  have hpos : ∀ j < a.length,
      (fib (g.getD j 0)).card = 3 ∧ ∑ k ∈ fib (g.getD j 0), a.getD k 0 = B := by
    intro j hj
    have hjg : j < g.length := by rw [← hag]; exact hj
    have hjm : j < ms.length := by rw [← hgm]; exact hjg
    have hz : j < (g.zip ms).length := by simp [hjg, hjm]
    have hmem : (g[j], ms[j]) ∈ g.zip ms := by
      have := List.getElem_mem hz
      rwa [List.getElem_zip] at this
    obtain ⟨⟨hsum, hcount⟩, hlen, hmask⟩ := hall _ hmem
    dsimp only at hsum hcount hlen hmask
    rw [eq_labelMask hlen hmask] at hsum hcount
    rw [List.getD_eq_getElem _ _ hjg]
    refine ⟨?_, ?_⟩
    · rw [hag, count_pick_labelMask] at hcount
      simpa only [fib, hag] using hcount
    · rw [sum_pick_labelMask a g g[j] hag] at hsum
      exact hsum
  -- The labels of the positions: each has three positions, so there are `|a| / 3` of them.
  let labels : Finset ℕ := (Finset.range a.length).image fun k => g.getD k 0
  have hcard : a.length = 3 * labels.card := by
    have h₁ := Finset.card_eq_sum_card_image (fun k => g.getD k 0) (Finset.range a.length)
    rw [Finset.card_range] at h₁
    rw [h₁, Finset.card_eq_sum_ones labels, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hl
    simpa [fib] using (hpos j (Finset.mem_range.mp hj)).1
  have hdiv : a.length / 3 = labels.card := by omega
  -- Number the labels.
  let e : labels ≃ Fin labels.card := labels.equivFin
  have hlab : ∀ j < a.length, g.getD j 0 ∈ labels := fun j hj =>
    Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)
  let num : ℕ → ℕ := fun j =>
    if hj : j < a.length then (e ⟨g.getD j 0, hlab j hj⟩ : ℕ) else 0
  have hnum : ∀ j (hj : j < a.length), num j = (e ⟨g.getD j 0, hlab j hj⟩ : ℕ) :=
    fun j hj => dite_eq_left hj
  let assign : List ℕ := (List.range a.length).map num
  have hassign : ∀ j < a.length, assign.getD j 0 = num j := by
    intro j hj
    rw [List.getD_eq_getElem _ _ (by simpa [assign] using hj)]
    simp [assign]
  -- The positions with number `t` are those whose label is the `t`-th label.
  have hfiber : ∀ t (ht : t < labels.card), ∀ j (hj : j < a.length),
      num j = t ↔ g.getD j 0 = (e.symm ⟨t, ht⟩ : ℕ) := by
    intro t ht j hj
    rw [hnum j hj]
    constructor
    · intro hn
      have : e ⟨g.getD j 0, hlab j hj⟩ = ⟨t, ht⟩ := Fin.ext hn
      rw [← this, Equiv.symm_apply_apply]
    · intro hl
      have : (⟨g.getD j 0, hlab j hj⟩ : labels) = e.symm ⟨t, ht⟩ := Subtype.ext hl
      rw [this, Equiv.apply_symm_apply]
  refine ⟨?_, ?_⟩
  · change a.length % 3 = 0
    omega
  change ∃ assign : List ℕ, assign.length = a.length ∧
    (∀ j < a.length, assign.getD j 0 < a.length / 3) ∧
    ∀ t < a.length / 3,
      ((List.range a.length).filter (fun j => assign.getD j 0 == t)).length = 3 ∧
      (Finset.range a.length).sum (fun j => if assign.getD j 0 = t then a.getD j 0 else 0) = B
  refine ⟨assign, by simp [assign], fun j hj => ?_, fun t ht => ?_⟩
  · rw [hassign j hj, hnum j hj, hdiv]
    exact (e _).isLt
  · rw [hdiv] at ht
    have hl : (e.symm ⟨t, ht⟩ : ℕ) ∈ labels := (e.symm ⟨t, ht⟩).2
    obtain ⟨j₀, hj₀, hj₀l⟩ := Finset.mem_image.mp hl
    obtain ⟨hc, hs⟩ := hpos j₀ (Finset.mem_range.mp hj₀)
    rw [hj₀l] at hc hs
    have hfib : ((Finset.range a.length).filter fun j => assign.getD j 0 = t) =
        fib (e.symm ⟨t, ht⟩ : ℕ) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, fib]
      constructor
      · rintro ⟨hj, hjt⟩
        exact ⟨hj, (hfiber t ht j hj).mp (by rw [← hassign j hj]; exact hjt)⟩
      · rintro ⟨hj, hjl⟩
        exact ⟨hj, by rw [hassign j hj]; exact (hfiber t ht j hj).mpr hjl⟩
    refine ⟨?_, ?_⟩
    · rw [length_filter_range]
      have hpq : ((Finset.range a.length).filter fun j => (assign.getD j 0 == t) = true) =
          (Finset.range a.length).filter fun j => assign.getD j 0 = t :=
        Finset.filter_congr fun j _ => beq_iff_eq
      rw [hpq, hfib]
      exact hc
    · rw [← Finset.sum_filter, hfib]
      exact hs

/-- The certificate of an assignment: the assignment as labels, and the mask of each label. -/
private def certificateOf (assign : List ℕ) : Certificate :=
  (assign, assign.map fun l => assign.map fun k => decide (k = l))

private theorem mem_zip_map_self {X Y : Type} (f : X → Y) :
    ∀ (us : List X) (p : X × Y), p ∈ us.zip (us.map f) → p.1 ∈ us ∧ p.2 = f p.1
  | [], _, h => by simp at h
  | u :: us, p, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · have := mem_zip_map_self f us p h
      exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩

/-- **Completeness.** A well-formed feasible instance passes the certificate of its
assignment. -/
private theorem check_complete {i : ThreePartitionInstance} {assign : List ℕ}
    (hlen : assign.length = i.1.length) (hlt : ∀ j < i.1.length, assign.getD j 0 < i.1.length / 3)
    (ht : ∀ t < i.1.length / 3,
      ((List.range i.1.length).filter (fun j => assign.getD j 0 == t)).length = 3 ∧
      (Finset.range i.1.length).sum
        (fun j => if assign.getD j 0 = t then i.1.getD j 0 else 0) = i.2) :
    check i (certificateOf assign) = true := by
  obtain ⟨a, B⟩ := i
  dsimp only at hlen hlt ht
  change check (a, B) (assign, assign.map fun l => assign.map fun k => decide (k = l)) = true
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq,
    List.length_map]
  refine ⟨hlen.symm, trivial, fun p hp => ?_⟩
  obtain ⟨hp₁, hp₂⟩ := mem_zip_map_self _ _ p hp
  rw [hp₂]
  obtain ⟨j, hj, hjp⟩ := List.getElem_of_mem hp₁
  have hjN : j < a.length := by rw [← hlen]; exact hj
  have hl := hlt j hjN
  rw [List.getD_eq_getElem _ _ hj, hjp] at hl
  obtain ⟨hc, hs⟩ := ht _ hl
  refine ⟨⟨?_, ?_⟩, by simp, fun q hq => (mem_zip_map_self _ _ q hq).2⟩
  · rw [sum_pick_labelMask a assign _ hlen.symm, Finset.sum_filter]
    exact hs
  · rw [length_filter_range] at hc
    have hpq : ((Finset.range a.length).filter fun j => (assign.getD j 0 == p.1) = true) =
        (Finset.range a.length).filter fun j => assign.getD j 0 = p.1 :=
      Finset.filter_congr fun j _ => beq_iff_eq
    rw [hpq] at hc
    rw [← hlen, count_pick_labelMask, hlen]
    exact hc

/-! ### The check on raw bit strings -/

-- Delimit each frame's payload `p` after normalizing it as a binary number: a frame `delimit p`
-- becomes `delimit (normalizeNat p)`.
private def normFrames : List Bool → List Bool :=
  blocks [] (fun b => [true, b]) (fun o => if o = some false then [true, true, false] else [false])

-- The SUBSET-SUM instance of the numbers with target `B`, read on `delimit A ++ R`.
private def numbersRaw (x : List Bool) : List Bool :=
  normFrames (delimit (afterFrame x)) ++ normFrames (firstFrame x)

-- The SUBSET-SUM instance of as many ones as numbers with target `3`, read on `delimit A ++ R`.
private def onesRaw (x : List Bool) : List Bool :=
  delimit (encodeNat 3) ++ marks (delimit (encodeNat 1)) (firstFrame x)

-- A mask bit `b` at a number labelled `k`, for a mask whose own label is `l`: `b` holds exactly
-- when the labels agree. Read on `delimit l ++ delimit k ++ b`.
private def bitOkRaw (l k b : List Bool) : Bool :=
  b.headD false == decide (decodeNat k = decodeNat l)

-- The mask `m` of a number labelled `l`, read on `delimit (delimit x ++ G) ++ delimit l ++ m`.
private def maskOkRaw (c l m : List Bool) : Bool :=
  ssCheck (numbersRaw (firstFrame c)) (unframeBits m) &&
    ssCheck (onesRaw (firstFrame c)) (unframeBits m) && all2 bitOkRaw l (afterFrame c) m

-- The check on a raw instance `x` and a raw certificate `w`.
private def checkRaw (x w : List Bool) : Bool :=
  all2 (fun _ _ _ => true) [] (firstFrame x) (firstFrame w) &&
    all2 maskOkRaw (delimit x ++ firstFrame w) (firstFrame w) (afterFrame w)

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := ThreePartitionInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem normFrames_frames (bs : List (List Bool)) :
    normFrames (bs.map delimit).flatten =
      (bs.map fun p => delimit (Cslib.Complexity.FramedCNF.normalizeNat p)).flatten := by
  induction bs with
  | nil => simp [normFrames]
  | cons p bs ih =>
    simp only [List.map_cons, List.flatten_cons]
    rw [normFrames, blocks_frame, ← normFrames, ih, List.nil_append,
      Cslib.Complexity.FramedCNF.normalizeNat]
    congr 1
    split
    · simp [Cslib.Complexity.Karp.Emit3.delimit_eq, List.flatMap_append]
    · simp [Cslib.Complexity.Karp.Emit3.delimit_eq]

private theorem encodeSS_eq (as : List ℕ) (t : ℕ) :
    encodeSS as t = delimit (encodeNat t) ++ bitEncode as := by
  rw [encodeSS]
  congr 1
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [List.flatMap_cons, ih]
    rfl

private theorem numbersRaw_eq {x : List Bool} {i : ThreePartitionInstance}
    (hx : bitDecode x = some i) : numbersRaw x = encodeSS i.1 i.2 := by
  obtain ⟨a, B⟩ := i
  obtain ⟨ha, hB⟩ := decode_pair_fields hx
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at ha
  obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp ha
  have hA := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hbs
  have hB' : decodeNat (afterFrame x) = B := Option.some.inj hB
  have h₁ : normFrames (delimit (afterFrame x)) = delimit (encodeNat B) := by
    have := normFrames_frames [afterFrame x]
    simpa [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, hB'] using this
  rw [numbersRaw, h₁, hA, normFrames_frames, encodeSS_eq,
    Cslib.Complexity.PolynomialEncoding.encode_decoded_nat_blocks]

private theorem onesRaw_eq {x : List Bool} {i : ThreePartitionInstance}
    (hx : bitDecode x = some i) : onesRaw x = encodeSS (List.replicate i.1.length 1) 3 := by
  obtain ⟨a, B⟩ := i
  obtain ⟨ha, -⟩ := decode_pair_fields hx
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at ha
  obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp ha
  rw [onesRaw, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hbs, marks_frames]
  simp [encodeSS, List.flatMap_replicate]

-- The payload of a decoded bit list reads back as that bit list.
private theorem unframeBits_of_decode {m v : List Bool}
    (h : bitDecode (α := List Bool) m = some v) : unframeBits m = v := by
  change (undelimitBlocks m).bind (List.mapM bitDecode) = some v at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
  clear h hb hm
  induction hf with
  | nil => simp [unframeBits]
  | cons hba _ ih =>
    rw [bool_eq_of_decode hba]
    simp only [List.map_cons, List.flatten_cons]
    simp only [unframeBits] at ih ⊢
    rw [blocks_frame, ih]
    rfl

private theorem ssCheck_encodeSS (as : List ℕ) (t : ℕ) (w : List Bool) :
    ssCheck (encodeSS as t) w = ((pick as w).sum == t) := by
  rw [Bool.eq_iff_iff, Cslib.Complexity.Karp.SSVerify.ssCheck_encode, beq_iff_eq]

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem maskOkRaw_eq {x G l m : List Bool} {i : ThreePartitionInstance} {g : List ℕ}
    {lv : ℕ} {mv : List Bool} (hx : bitDecode x = some i) (hG : bitDecode G = some g)
    (hl : bitDecode (α := ℕ) l = some lv) (hm : bitDecode (α := List Bool) m = some mv) :
    maskOkRaw (delimit x ++ G) l m =
      (((pick i.1 mv).sum == i.2) && ((pick (List.replicate i.1.length 1) mv).sum == 3) &&
        (decide (g.length = mv.length) &&
          (g.zip mv).all fun q => q.2 == decide (q.1 = lv))) := by
  simp only [maskOkRaw, firstFrame_delimit, afterFrame_delimit, numbersRaw_eq hx, onesRaw_eq hx,
    unframeBits_of_decode hm, ssCheck_encodeSS]
  congr 1
  refine all2_decode (Q := fun kv bv => bv == decide (kv = lv)) hG hm fun k b kv bv hk hb => ?_
  rw [bitOkRaw, bool_eq_of_decode hb, decodeNat_eq_of_decode hk, decodeNat_eq_of_decode hl]
  rfl

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : ThreePartitionInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : checkRaw x w = check i c := by
  obtain ⟨a, B⟩ := i
  obtain ⟨g, ms⟩ := c
  obtain ⟨ha, -⟩ := decode_pair_fields hx
  obtain ⟨hG, hM⟩ := decode_pair_fields hw
  simp only [checkRaw, check]
  rw [all2_decode (Q := fun _ _ => true) ha hG fun _ _ _ _ _ _ => rfl,
    all2_decode hG hM fun l m lv mv hl hm => maskOkRaw_eq hx hG hl hm]
  have htrue : ((a.zip g).all fun _ => true) = true := List.all_eq_true.mpr fun _ _ => rfl
  rw [htrue, Bool.and_true]

private theorem verify_of_decode {x w : List Bool} {i : ThreePartitionInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := ThreePartitionInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyNormFrames : IsPolyTime normFrames := polyBlocks _ _ _

private theorem polyNumbersRaw : IsPolyTime numbersRaw :=
  polyAppend ((polyAfterFrame.comp polyDelimit).comp polyNormFrames)
    (polyFirstFrame.comp polyNormFrames)

private theorem polyOnesRaw : IsPolyTime onesRaw :=
  polyAppend (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst _)
    (polyFirstFrame.comp (polyBlocks _ _ _))

private theorem polySS {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => ssCheck (f s) (g s) :=
  (polyPair hf hg).comp Cslib.Complexity.Karp.isPolyTime_ssCheck

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hBit : IsPolyTime fun s => bitOkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine (fun x y => x == y) (polyHead (hA.comp hA)) (polyNatEq (hA.comp hF) hF)
  have hMask : IsPolyTime fun s => maskOkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (combine Bool.and
      (polySS ((hF.comp hF).comp polyNumbersRaw) ((hA.comp hA).comp hu))
      (polySS ((hF.comp hF).comp polyOnesRaw) ((hA.comp hA).comp hu)))
      (polyAll2 hBit (hA.comp hF) (hF.comp hA) (hA.comp hA))
  have hTrue : IsPolyTime fun s => (fun _ _ _ : List Bool => true) (firstFrame s)
      (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyHead (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true])
  exact combine Bool.and
    (polyAll2 hTrue (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [])
      (hX.comp hF) (hW.comp hF))
    (polyAll2 hMask (polyPack hX (hW.comp hF)) (hW.comp hF) (hW.comp hA))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable ThreePartitionInstance :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list (polyDecodable_list polyDecodable_bool))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### The certificate is short -/

/-- **The certificate is short.** The certificate of an assignment of a feasible instance is at
most `10 (|x| + 1)²` bits long on an encoding `x`. -/
private theorem length_certificateOf_le {x : List Bool} {i : ThreePartitionInstance}
    (hx : bitDecode x = some i) {assign : List ℕ} (hlen : assign.length = i.1.length)
    (hlt : ∀ j < i.1.length, assign.getD j 0 < i.1.length / 3) :
    (bitEncode (certificateOf assign)).length ≤ 10 * (x.length + 1) ^ 2 := by
  obtain ⟨a, B⟩ := i
  dsimp only at hlen hlt
  have hN : a.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_fst_list_length_le hx
  set N := a.length
  -- The labels are below `N`.
  have hlab : (bitEncode assign).length ≤ N * (2 * N + 1) := by
    refine Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le assign N
      hlen.le fun l hl => ?_
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    have hjN : j < N := by rw [← hlen]; exact hj
    have := hlt j hjN
    rw [List.getD_eq_getElem _ _ hj] at this
    omega
  -- Each mask has `N` bits.
  have hmasks : ∀ ms : List (List Bool), (∀ m ∈ ms, m.length = N) →
      (bitEncode ms).length = ms.length * (6 * N + 1) := by
    intro ms hms
    induction ms with
    | nil => simp only [List.length_nil, Nat.zero_mul]; rfl
    | cons m ms ih =>
      change (delimit (bitEncode m) ++ bitEncode ms).length = _
      rw [List.length_append, length_delimit, length_bitEncode_bits, hms m (by simp),
        ih fun m' hm' => hms m' (by simp [hm'])]
      simp only [List.length_cons]
      ring
  have hcert : (bitEncode (certificateOf assign)).length =
      2 * (bitEncode assign).length + 1 + N * (6 * N + 1) := by
    have hms : ∀ m ∈ (assign.map fun l => assign.map fun k => decide (k = l)), m.length = N := by
      simp [hlen]
    change (delimit (bitEncode assign) ++
      bitEncode (assign.map fun l => assign.map fun k => decide (k = l))).length = _
    rw [List.length_append, length_delimit, hmasks _ hms, List.length_map, hlen]
  rw [hcert]
  nlinarith

/-- **3-PARTITION belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem threePartition_mem_NP :
    threePartitionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 10 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := ThreePartitionInstance) x with
  | none =>
    simp [threePartitionDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [threePartitionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨-, assign, hlen, hlt, ht⟩
      refine ⟨bitEncode (certificateOf assign), ?_, ?_⟩
      · simpa using length_certificateOf_le hx hlen hlt
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hlen hlt ht
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.ThreePartition
