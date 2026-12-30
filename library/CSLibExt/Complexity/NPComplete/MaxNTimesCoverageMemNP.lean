/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaxNTimesCoverageDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SSVerifierSum

/-!
# MAXIMUM n-TIMES COVERAGE belongs to NP

A certificate for an instance `(n, R, w, k, τ)` is a tuple `(M, C, J, Cols, Ts, V, W)`: a mask
`M` over the rows and the number `C` of rows it chooses; a list `J` of elements; for each element
`j` of `J` its column `R[·][j]` in `Cols`, the number of times the chosen rows cover it in `Ts`,
and its weight `w[j]` in `V`; and the total `W` of `V`. `check` asks that every row has one entry
per weight, that the mask has one bit per row and chooses `C ≤ k` rows, that the elements of `J`
are distinct and below the number of weights, that `Cols`, `Ts` and `V` hold what they should for
each of them, that each is covered at least `n` times, and that `τ ≤ W`.

* `check_sound`: the rows chosen by the mask (`select`) are a sublist of at most `k` rows, and
  they cover every element of `J` at least `n` times; as these elements are distinct, the weight
  they cover is at least `W ≥ τ`.
* `check_complete`: a mask choosing at most `k` rows that cover weight at least `τ` at least `n`
  times passes with the certificate `certOf`, which lists every element they cover at least `n`
  times; every sublist of the rows is chosen by a mask (`exists_select`). The certificate has at
  most `60 (|x| + 1)³` bits on an encoding `x` of the instance (`length_certOf_le`).
* `verify`: the check on bit strings, read on the raw input with the loops over frames of
  `Cslib.Complexity.PolynomialEncoding.FrameLoop`. The sums are checked with the SUBSET-SUM
  verifier `Cslib.Complexity.Karp.SSVerify.ssCheck` on canonical binary numbers: the number of
  chosen rows as the sum of a `1` for each row under the mask, the coverage of an element as the
  sum of its column under the mask, and `W` as the sum of `V`. The distinctness of `J` is the
  frame-multiplicity check `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` on
  canonical codes. `checkRaw_eq` relates the raw check to `check`, and `polyVerify` says that it
  is polynomial-time.
* `maxNTimesCoverage_mem_NP`: MAXIMUM n-TIMES COVERAGE belongs to NP.

`select`, `select_sublist` and `exists_select` are adapted, for lists of any type, from
`Cslib.Complexity.Karp.SSVerify.pick`, `Cslib.Complexity.Karp.SSVerify.pick_sublist` and
`Cslib.Complexity.Karp.SSVerify.exists_pick`. `natStep`, `natFinish`, `scan_nat_aux` and
`scan_nat` are copied from the private helpers of the same names in
`CSLibExt.Complexity.NPComplete.KAnonymityMemNP`, and `frames_of_decode` is the forward direction
of its private `bitDecode_list_iff`, whose reverse direction `decode_frames` follows;
`frames_of_decode` and `frameAt_of_le` are also adapted from the private `blocks_of_decode` of
`CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`. `verify`,
`decodeNat_eq_of_decode`, `verify_of_decode`, `verify_of_decode_none_left`,
`verify_of_decode_none_right`, `polyVerify` and `size_decodeNat_le` are copied, for this module's
types, from those in `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, and the proof
of `maxNTimesCoverage_mem_NP` follows that of `conjunctiveBooleanQuery_mem_NP` there.
`length_encode_list_le` generalizes the statement and proof of
`Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le` to lists of any type.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaxNTimesCoverage

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameMap
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.FramedCNF (normalizeNat)
open Cslib.Complexity.Karp.SSVerify (ssCheck pick)

/-! ### Rows chosen by a mask -/

/-- The entries of `l` whose bit in `w` is true, in order; missing bits count as false. -/
private def select {α : Type} : List α → List Bool → List α
  | [], _ => []
  | a :: l, w => if w.headD false then a :: select l w.tail else select l w.tail

private theorem select_sublist {α : Type} : ∀ (l : List α) (w : List Bool), (select l w).Sublist l
  | [], _ => List.Sublist.slnil
  | a :: l, w => by
    unfold select
    split
    · exact (select_sublist l w.tail).cons_cons a
    · exact (select_sublist l w.tail).cons a

-- Every sublist is chosen by a mask as long as the list.
private theorem exists_select {α : Type} {s l : List α} (h : s.Sublist l) :
    ∃ w : List Bool, w.length = l.length ∧ select l w = s := by
  induction h with
  | slnil => exact ⟨[], rfl, rfl⟩
  | cons a _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    exact ⟨false :: w, by simp [hw], by simp [select, hs]⟩
  | cons_cons a _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    exact ⟨true :: w, by simp [hw], by simp [select, hs]⟩

-- Picking numbers computed from the entries is computing them on the chosen entries.
private theorem pick_map {α : Type} (f : α → ℕ) :
    ∀ (l : List α) (w : List Bool), pick (l.map f) w = (select l w).map f
  | [], _ => rfl
  | a :: l, w => by
    simp only [List.map_cons, pick, select]
    split <;> simp [pick_map f l w.tail]

-- The ones picked by a mask count the chosen entries.
private theorem count_select {α : Type} (l : List α) (w : List Bool) :
    (pick (List.replicate l.length 1) w).sum = (select l w).length := by
  rw [← List.map_const', pick_map]
  simp

/-! ### The check on decoded instances -/

/-- A certificate: the mask `M` of the chosen rows and their number `C`; distinct elements `J`
covered at least `n` times; for each of them its column `Cols` in the rows, the number `Ts` of
times the chosen rows cover it and its weight `V`; and the total weight `W` of `J`. -/
private abbrev Certificate :=
  List Bool × ℕ × List ℕ × List (List ℕ) × List ℕ × List ℕ × ℕ

/-- The check of a certificate. -/
private def check (i : Instance) (c : Certificate) : Bool :=
  i.2.1.all (fun row => decide (row.length = i.2.2.1.length)) &&
    decide (c.1.length = i.2.1.length) &&
    decide ((pick (List.replicate i.2.1.length 1) c.1).sum = c.2.1) &&
    decide (c.2.1 ≤ i.2.2.2.1) &&
    c.2.2.1.all (fun j => decide (c.2.2.1.count j < 2)) &&
    c.2.2.1.all (fun j => decide (j < i.2.2.1.length)) &&
    (decide (c.2.2.1.length = c.2.2.2.2.2.1.length) &&
      (c.2.2.1.zip c.2.2.2.2.2.1).all fun p => decide (p.2 = i.2.2.1.getD p.1 0)) &&
    (decide (c.2.2.1.length = c.2.2.2.1.length) &&
      (c.2.2.1.zip c.2.2.2.1).all fun p => decide (i.2.1.length = p.2.length) &&
        (i.2.1.zip p.2).all fun q => decide (q.2 = q.1.getD p.1 0)) &&
    (decide (c.2.2.2.1.length = c.2.2.2.2.1.length) &&
      (c.2.2.2.1.zip c.2.2.2.2.1).all fun p => decide ((pick p.1 c.1).sum = p.2) &&
        decide (i.1 ≤ p.2)) &&
    decide (c.2.2.2.2.2.1.sum = c.2.2.2.2.2.2) &&
    decide (i.2.2.2.2 ≤ c.2.2.2.2.2.2)

-- A test holds on all pairs of a `zip` exactly when it holds at each common index.
private theorem zip_all_iff {X Y : Type} (l₁ : List X) (l₂ : List Y) (f : X × Y → Bool) :
    (l₁.zip l₂).all f = true ↔
      ∀ t (h₁ : t < l₁.length) (h₂ : t < l₂.length), f (l₁[t], l₂[t]) = true := by
  rw [List.all_eq_true]
  constructor
  · intro h t h₁ h₂
    apply h
    have ht : t < (l₁.zip l₂).length := by simp [h₁, h₂]
    have := List.getElem_mem ht
    rwa [List.getElem_zip] at this
  · intro h p hp
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hp
    rw [List.getElem_zip]
    exact h t (by simp at ht; omega) (by simp at ht; omega)

-- Lists of equal length related at every index by a function are its image.
private theorem eq_map_of_zip {X Y : Type} [DecidableEq Y] {l₁ : List X} {l₂ : List Y} (f : X → Y)
    (hl : l₁.length = l₂.length) (h : (l₁.zip l₂).all (fun p => decide (p.2 = f p.1)) = true) :
    l₂ = l₁.map f := by
  rw [zip_all_iff] at h
  refine List.ext_getElem (by simp [hl]) fun t h₁ h₂ => ?_
  simpa using h t (by simpa using h₂) h₁

-- The covered weight sums the weights of the covered elements.
private theorem coveredWeight_eq (n : ℕ) (sub : List (List ℕ)) (weights : List ℕ) :
    coveredWeight n sub weights = (((List.range weights.length).filter fun e =>
      n ≤ (sub.map fun row => row.getD e 0).sum).map fun e => weights.getD e 0).sum := by
  unfold coveredWeight
  generalize (List.range weights.length).filter _ = l
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, ih]

/-- **Soundness.** A passing certificate gives a well-formed instance with at most `k` rows that
cover weight at least `τ` at least `n` times. -/
private theorem check_sound {i : Instance} {c : Certificate} (h : check i c = true) :
    WellFormed i ∧ Feasible i := by
  obtain ⟨n, R, w, k, τ⟩ := i
  obtain ⟨M, C, J, Cols, Ts, V, W⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hwf, hM⟩, hC⟩, hCk⟩, hJnd⟩, hJlt⟩, ⟨hJV, hV⟩⟩, ⟨hJC, hCols⟩⟩, ⟨hCT, hTs⟩⟩,
    hW⟩, hτ⟩ := h
  refine ⟨fun row hrow => by simpa using List.all_eq_true.1 hwf row hrow, select R M,
    select_sublist R M, by rw [← hC, count_select] at hCk; exact hCk, ?_⟩
  have hVeq := eq_map_of_zip (fun j => w.getD j 0) hJV hV
  rw [zip_all_iff] at hCols hTs
  have hnd : J.Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro j
    by_cases hj : j ∈ J
    · have := List.all_eq_true.1 hJnd j hj
      simp only [decide_eq_true_eq] at this
      omega
    · rw [List.count_eq_zero_of_not_mem hj]
      omega
  have hsub : J ⊆ (List.range w.length).filter fun e =>
      n ≤ ((select R M).map fun row => row.getD e 0).sum := by
    intro j hj
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hj
    have h₁ := hCols t ht (by omega)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h₁
    have hcol := eq_map_of_zip (fun row => row.getD J[t] 0) h₁.1 h₁.2
    have h₂ := hTs t (by omega) (by omega)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h₂
    rw [hcol, pick_map] at h₂
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
    refine ⟨by simpa using List.all_eq_true.1 hJlt _ hj, ?_⟩
    rw [h₂.1]
    exact h₂.2
  obtain ⟨l, hperm, hsl⟩ := hnd.subperm hsub
  rw [coveredWeight_eq]
  calc τ ≤ W := hτ
    _ = (J.map fun j => w.getD j 0).sum := by rw [← hW, hVeq]
    _ = (l.map fun j => w.getD j 0).sum := (hperm.map _).sum_eq.symm
    _ ≤ _ := (hsl.map _).sum_le_sum fun _ _ => Nat.zero_le _

-- A list paired with its image passes the image test.
private theorem zip_map_all {X Y : Type} [DecidableEq Y] (l : List X) (f : X → Y) :
    (l.zip (l.map f)).all (fun p => decide (p.2 = f p.1)) = true := by
  rw [zip_all_iff]
  intro t h₁ h₂
  simp

/-- The certificate of the rows chosen by a mask `M`: the elements they cover at least `n` times,
with their columns, the number of times the chosen rows cover them and their weights. -/
private def certOf (i : Instance) (M : List Bool) : Certificate :=
  let J := (List.range i.2.2.1.length).filter fun e =>
    i.1 ≤ ((select i.2.1 M).map fun row => row.getD e 0).sum
  (M, (select i.2.1 M).length, J, J.map (fun j => i.2.1.map fun row => row.getD j 0),
    J.map (fun j => ((select i.2.1 M).map fun row => row.getD j 0).sum),
    J.map (fun j => i.2.2.1.getD j 0), (J.map fun j => i.2.2.1.getD j 0).sum)

/-- **Completeness.** The rows chosen by a mask, at most `k` of them, that cover weight at least
`τ` at least `n` times give a passing certificate for a well-formed instance. -/
private theorem check_complete {i : Instance} (hw : WellFormed i) {M : List Bool}
    (hM : M.length = i.2.1.length) (hk : (select i.2.1 M).length ≤ i.2.2.2.1)
    (hτ : i.2.2.2.2 ≤ coveredWeight i.1 (select i.2.1 M) i.2.2.1) :
    check i (certOf i M) = true := by
  obtain ⟨n, R, w, k, τ⟩ := i
  dsimp only at hw hM hk hτ
  rw [coveredWeight_eq] at hτ
  unfold check certOf
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨List.all_eq_true.2 fun row hr => decide_eq_true (hw row hr), decide_eq_true hM⟩,
    decide_eq_true (count_select R M)⟩, decide_eq_true hk⟩, ?_⟩, ?_⟩,
    ⟨decide_eq_true (by simp), zip_map_all _ _⟩⟩, ⟨decide_eq_true (by simp), ?_⟩⟩,
    ⟨decide_eq_true (by simp), ?_⟩⟩, decide_eq_true trivial⟩, decide_eq_true hτ⟩
  · refine List.all_eq_true.2 fun j hj => decide_eq_true ?_
    have hnd : ((List.range w.length).filter fun e =>
        n ≤ ((select R M).map fun row => row.getD e 0).sum).Nodup := List.nodup_range.filter _
    have := List.nodup_iff_count_le_one.1 hnd j
    omega
  · refine List.all_eq_true.2 fun j hj => decide_eq_true ?_
    exact List.mem_range.1 (List.mem_filter.1 hj).1
  · rw [zip_all_iff]
    intro t h₁ h₂
    simp only [List.getElem_map, Bool.and_eq_true, decide_eq_true_eq, List.length_map, true_and]
    exact zip_map_all _ _
  · rw [zip_all_iff]
    intro t h₁ h₂
    simp only [List.getElem_map, Bool.and_eq_true, decide_eq_true_eq, pick_map]
    refine ⟨trivial, ?_⟩
    have := (List.mem_filter.1 (List.getElem_mem (l := (List.range w.length).filter fun e =>
      n ≤ ((select R M).map fun row => row.getD e 0).sum) (by simpa using h₁))).2
    simpa using this

/-! ### The check on raw bit strings -/

-- The fields of an instance `(n, R, w, k, τ)`, read on its encoding.
private def nR (x : List Bool) : List Bool := firstFrame x
private def rowsR (x : List Bool) : List Bool := firstFrame (afterFrame x)
private def wtsR (x : List Bool) : List Bool := firstFrame (afterFrame (afterFrame x))
private def kR (x : List Bool) : List Bool := firstFrame (afterFrame (afterFrame (afterFrame x)))
private def tauR (x : List Bool) : List Bool := afterFrame (afterFrame (afterFrame (afterFrame x)))

-- The fields of a certificate `(M, C, J, Cols, Ts, V, W)`, read on its encoding.
private def maskR (w : List Bool) : List Bool := firstFrame w
private def numR (w : List Bool) : List Bool := firstFrame (afterFrame w)
private def idxR (w : List Bool) : List Bool := firstFrame (afterFrame (afterFrame w))
private def colsR (w : List Bool) : List Bool :=
  firstFrame (afterFrame (afterFrame (afterFrame w)))
private def timesR (w : List Bool) : List Bool :=
  firstFrame (afterFrame (afterFrame (afterFrame (afterFrame w))))
private def valsR (w : List Bool) : List Bool :=
  firstFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame w)))))
private def totalR (w : List Bool) : List Bool :=
  afterFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame w)))))

-- The scan that makes a binary payload canonical: copy it, and end it with `true` if it ends
-- with `false`.
private def natStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

private def natFinish (q : Option Bool) : List Bool := if q = some false then [true] else []

-- The canonical frames of the numbers of a raw list.
private def natsRaw (xs : List Bool) : List Bool := frameMap natStep natFinish none xs

-- The masked sum of the numbers `xs` is `t`, read on raw numbers made canonical.
private def sumRaw (t xs mask : List Bool) : Bool :=
  ssCheck (delimit (normalizeNat t) ++ natsRaw xs) mask

private def trueRaw (_c _a _b : List Bool) : Bool := true

-- A row has as many entries as there are weights, read on `delimit W ++ row`.
private def rowOkRaw (W row : List Bool) : Bool := all2 trueRaw [] row W

-- An element index is below the number of weights, read on `delimit W ++ j`.
private def idxOkRaw (W j : List Bool) : Bool := frameLt j W

-- The weight `v` given for the element `j`, read on `delimit W ++ delimit j ++ v`.
private def weightOkRaw (W j v : List Bool) : Bool :=
  decide (decodeNat v = decodeNat (frameAt j W))

-- The entry `c` of a column is the entry of `row` at the index `j`, read on
-- `delimit j ++ delimit row ++ c`.
private def entryOkRaw (j row c : List Bool) : Bool :=
  decide (decodeNat c = decodeNat (frameAt j row))

-- The column `col` given for the element `j`, read on `delimit R ++ delimit j ++ col`.
private def colOkRaw (R j col : List Bool) : Bool := all2 entryOkRaw j R col

-- The chosen rows cover an element `T` times, at least `n` times, read on
-- `delimit (delimit M ++ n) ++ delimit col ++ T`.
private def countOkRaw (c col T : List Bool) : Bool :=
  sumRaw T col (unframeBits (firstFrame c)) && !decide (decodeNat T < decodeNat (afterFrame c))

-- The check on a raw instance `x` and a raw certificate `w`.
private def checkRaw (x w : List Bool) : Bool :=
  allF rowOkRaw (wtsR x) (rowsR x) && all2 trueRaw [] (maskR w) (rowsR x) &&
    sumRaw (numR w) (marks (delimit [true]) (rowsR x)) (unframeBits (maskR w)) &&
    !decide (decodeNat (kR x) < decodeNat (numR w)) &&
    Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck false (natsRaw (idxR w))
      [true, true] &&
    allF idxOkRaw (wtsR x) (idxR w) && all2 weightOkRaw (wtsR x) (idxR w) (valsR w) &&
    all2 colOkRaw (rowsR x) (idxR w) (colsR w) &&
    all2 countOkRaw (delimit (maskR w) ++ nR x) (colsR w) (timesR w) &&
    sumRaw (totalR w) (valsR w) (frameMarks (valsR w)) &&
    !decide (decodeNat (totalR w) < decodeNat (tauR x))

-- The verifier: the instance and the certificate decode, and the check passes.
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := Instance) q.1).isSome && (bitDecode (α := Certificate) q.2).isSome &&
    checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

-- A raw list that decodes is the frames of payloads that decode to its elements.
private theorem frames_of_decode {α : Type} [BitstringEncoding α] {r : List Bool} {as : List α}
    (h : bitDecode r = some as) :
    ∃ ps : List (List Bool), r = (ps.map delimit).flatten ∧
      List.Forall₂ (fun p a => bitDecode p = some a) ps as := by
  change (undelimitBlocks r).bind (List.mapM bitDecode) = some as at h
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨ps, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hps,
    List.mapM_eq_some_iff_forall₂.mp hm⟩

-- Past the last frame, `frameAt` gives the empty payload.
private theorem frameAt_of_le {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) {j : List Bool} (hj : as.length ≤ decodeNat j) :
    frameAt j x = [] := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hl := (List.mapM_eq_some_iff_forall₂.mp hm).length_eq
  simp only [frameAt, hb]
  exact List.getD_eq_default _ _ (by omega)

-- The number at a binary index of a decoded list of numbers, `0` past its end.
private theorem nat_at {xs : List Bool} {as : List ℕ} (h : bitDecode xs = some as)
    (j : List Bool) : decodeNat (frameAt j xs) = as.getD (decodeNat j) 0 := by
  by_cases hj : decodeNat j < as.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact decodeNat_eq_of_decode (frameAt_decode h hj)
  · rw [frameAt_of_le h (by omega), List.getD_eq_default _ _ (by omega)]
    rfl

-- A decoded list of bits is its own canonical encoding, so `unframeBits` reads it back.
private theorem unframeBits_of_decode {r : List Bool} {bs : List Bool}
    (h : bitDecode r = some bs) : unframeBits r = bs := by
  obtain ⟨ps, rfl, hf⟩ := frames_of_decode h
  have he : (ps.map delimit).flatten = bitEncode bs := by
    rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap]
    clear h
    induction hf with
    | nil => rfl
    | cons hp _ ih =>
      rw [List.map_cons, List.flatten_cons, ih, List.flatMap_cons, bool_eq_of_decode hp]
      rfl
  rw [he, unframeBits_encode]

private theorem scan_nat_aux (p : List Bool) (q : Option Bool) :
    scan natStep natFinish q p = p ++ natFinish (p.getLast?.or q) := by
  induction p generalizing q with
  | nil => rfl
  | cons b p ih =>
    simp only [scan, natStep, ih, List.cons_append]
    cases p <;> simp [List.getLast?_cons]

private theorem scan_nat (p : List Bool) : scan natStep natFinish none p = normalizeNat p := by
  rw [scan_nat_aux, normalizeNat]
  cases h : p.getLast? with
  | none => simp [natFinish]
  | some b => cases b <;> simp [natFinish]

-- The scan on every frame of a raw list of numbers gives the frames of their canonical codes.
private theorem natsRaw_eq {r : List Bool} {as : List ℕ} (h : bitDecode r = some as) :
    natsRaw r = ((as.map encodeNat).map delimit).flatten := by
  obtain ⟨ps, rfl, hf⟩ := frames_of_decode h
  rw [natsRaw, frameMap_frames]
  clear h
  induction hf with
  | nil => rfl
  | cons hp _ ih =>
    simp only [scan_nat, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode] at ih ⊢
    simp only [List.map_cons, List.flatten_cons, ih, decodeNat_eq_of_decode hp]

-- The masked sum, read on raw numbers made canonical.
private theorem sumRaw_eq {t xs : List Bool} {as : List ℕ} (h : bitDecode xs = some as)
    (mask : List Bool) : sumRaw t xs mask = decide ((pick as mask).sum = decodeNat t) := by
  have he : delimit (normalizeNat t) ++ natsRaw xs =
      Cslib.Complexity.Karp.encodeSS as (decodeNat t) := by
    rw [natsRaw_eq h, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      Cslib.Complexity.Karp.encodeSS, List.flatMap_def, List.map_map]
    rfl
  rw [sumRaw, he, Bool.eq_iff_iff, Cslib.Complexity.Karp.SSVerify.ssCheck_encode,
    decide_eq_true_iff]

-- On the frames of the canonical codes of a list of numbers, the multiplicity check says that
-- each entry occurs fewer than twice.
private theorem countCheck_codes (τ : List ℕ) :
    Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck false
        ((τ.map encodeNat).map delimit).flatten [true, true] =
      τ.all fun t => decide (τ.count t < 2) := by
  have hinj : Function.Injective encodeNat := Function.LeftInverse.injective decode_encodeNat
  rw [Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck, undelimitBlocks_flatten_delimit]
  simp only [List.all_map, Function.comp_def, List.count_map_of_injective _ _ hinj]
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  refine forall₂_congr fun t _ => ?_
  simp only [List.length_cons, List.length_nil, beq_iff_eq, decide_eq_false_iff_not,
    decide_eq_true_eq]
  omega

private theorem decode_frames {α : Type} [BitstringEncoding α] (ps : List (List Bool)) :
    bitDecode (α := List α) (ps.map delimit).flatten = ps.mapM bitDecode := by
  change (undelimitBlocks _).bind (List.mapM bitDecode) = _
  rw [undelimitBlocks_flatten_delimit]
  rfl

-- One `1` for every row.
private theorem marks_ones {r : List Bool} {R : List (List ℕ)} (h : bitDecode r = some R) :
    bitDecode (α := List ℕ) (marks (delimit [true]) r) = some (List.replicate R.length 1) := by
  obtain ⟨ps, rfl, hf⟩ := frames_of_decode h
  rw [marks_frames, ← hf.length_eq]
  have he : (List.replicate ps.length (delimit [true])).flatten =
      ((List.replicate ps.length [true]).map delimit).flatten := by
    rw [List.map_replicate]
  rw [he, decode_frames, List.mapM_eq_some_iff_forall₂]
  clear he hf h
  induction ps with
  | nil => exact List.Forall₂.nil
  | cons p ps ih => exact List.Forall₂.cons rfl ih

-- The mask of a decoded list selects every entry.
private theorem frameMarks_of_decode {α : Type} [BitstringEncoding α] {r : List Bool}
    {as : List α} (h : bitDecode r = some as) : frameMarks r = List.replicate as.length true := by
  obtain ⟨ps, rfl, hf⟩ := frames_of_decode h
  rw [frameMarks_frames, hf.length_eq]

private theorem inst_fields {x : List Bool} {i : Instance} (hx : bitDecode x = some i) :
    bitDecode (nR x) = some i.1 ∧ bitDecode (rowsR x) = some i.2.1 ∧
      bitDecode (wtsR x) = some i.2.2.1 ∧ bitDecode (kR x) = some i.2.2.2.1 ∧
      bitDecode (tauR x) = some i.2.2.2.2 := by
  obtain ⟨n, R, w, k, τ⟩ := i
  obtain ⟨h₁, hx₁⟩ := decode_pair_fields hx
  obtain ⟨h₂, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨h₃, hx₃⟩ := decode_pair_fields hx₂
  obtain ⟨h₄, h₅⟩ := decode_pair_fields hx₃
  exact ⟨h₁, h₂, h₃, h₄, h₅⟩

private theorem cert_fields {w : List Bool} {c : Certificate} (hw : bitDecode w = some c) :
    bitDecode (maskR w) = some c.1 ∧ bitDecode (numR w) = some c.2.1 ∧
      bitDecode (idxR w) = some c.2.2.1 ∧ bitDecode (colsR w) = some c.2.2.2.1 ∧
      bitDecode (timesR w) = some c.2.2.2.2.1 ∧ bitDecode (valsR w) = some c.2.2.2.2.2.1 ∧
      bitDecode (totalR w) = some c.2.2.2.2.2.2 := by
  obtain ⟨M, C, J, Cols, Ts, V, W⟩ := c
  obtain ⟨h₁, hw₁⟩ := decode_pair_fields hw
  obtain ⟨h₂, hw₂⟩ := decode_pair_fields hw₁
  obtain ⟨h₃, hw₃⟩ := decode_pair_fields hw₂
  obtain ⟨h₄, hw₄⟩ := decode_pair_fields hw₃
  obtain ⟨h₅, hw₅⟩ := decode_pair_fields hw₄
  obtain ⟨h₆, h₇⟩ := decode_pair_fields hw₅
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩

private theorem all_true_and {X Y : Type} (b : Bool) (l₁ : List X) (l₂ : List Y) :
    (b && (l₁.zip l₂).all fun _ => true) = b := by
  simp

private theorem rowOkRaw_eq {W row : List Bool} {ws r : List ℕ} (hW : bitDecode W = some ws)
    (hr : bitDecode row = some r) : rowOkRaw W row = decide (r.length = ws.length) := by
  rw [rowOkRaw, all2_decode (Q := fun _ _ => true) hr hW (fun _ _ _ _ _ _ => rfl), all_true_and]

private theorem weightOkRaw_eq {W j v : List Bool} {ws : List ℕ} {jj vv : ℕ}
    (hW : bitDecode W = some ws) (hj : bitDecode (α := ℕ) j = some jj)
    (hv : bitDecode (α := ℕ) v = some vv) : weightOkRaw W j v = decide (vv = ws.getD jj 0) := by
  rw [weightOkRaw, nat_at hW, decodeNat_eq_of_decode hj, decodeNat_eq_of_decode hv]

private theorem colOkRaw_eq {R j col : List Bool} {rows : List (List ℕ)} {jj : ℕ}
    {cs : List ℕ} (hR : bitDecode R = some rows) (hj : bitDecode (α := ℕ) j = some jj)
    (hcol : bitDecode col = some cs) :
    colOkRaw R j col = (decide (rows.length = cs.length) &&
      (rows.zip cs).all fun q => decide (q.2 = q.1.getD jj 0)) := by
  rw [colOkRaw, all2_decode (Q := fun r cc => decide (cc = r.getD jj 0)) hR hcol]
  intro row c r cc hr hc
  rw [entryOkRaw, nat_at hr, decodeNat_eq_of_decode hj, decodeNat_eq_of_decode hc]

private theorem countOkRaw_eq {Mr col T : List Bool} {M : List Bool} {cs : List ℕ} {t : ℕ}
    (hM : bitDecode Mr = some M) (hcol : bitDecode col = some cs)
    (hT : bitDecode (α := ℕ) T = some t) (nr : List Bool) :
    countOkRaw (delimit Mr ++ nr) col T =
      (decide ((pick cs M).sum = t) && decide (decodeNat nr ≤ t)) := by
  rw [countOkRaw, firstFrame_delimit, afterFrame_delimit, sumRaw_eq hcol,
    unframeBits_of_decode hM, decodeNat_eq_of_decode hT]
  congr 1
  rw [Bool.eq_iff_iff]
  simp

-- On a decoded instance and certificate, the raw check is the check.
private theorem checkRaw_eq {x w : List Bool} {i : Instance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : checkRaw x w = check i c := by
  obtain ⟨n, R, ws, k, τ⟩ := i
  obtain ⟨M, C, J, Cols, Ts, V, W⟩ := c
  obtain ⟨hn, hR, hW, hk, hτ⟩ := inst_fields hx
  obtain ⟨hM, hC, hJ, hCols, hTs, hV, hWt⟩ := cert_fields hw
  dsimp only at hn hR hW hk hτ hM hC hJ hCols hTs hV hWt
  have e₁ : (!decide (decodeNat (kR x) < decodeNat (numR w))) = decide (C ≤ k) := by
    rw [decodeNat_eq_of_decode hk, decodeNat_eq_of_decode hC, Bool.eq_iff_iff]
    simp
  have e₂ : (!decide (decodeNat (totalR w) < decodeNat (tauR x))) = decide (τ ≤ W) := by
    rw [decodeNat_eq_of_decode hWt, decodeNat_eq_of_decode hτ, Bool.eq_iff_iff]
    simp
  rw [checkRaw, check, allF_decode hR (fun row r hr => rowOkRaw_eq hW hr),
    all2_decode (Q := fun _ _ => true) hM hR (fun _ _ _ _ _ _ => rfl), all_true_and,
    sumRaw_eq (marks_ones hR), unframeBits_of_decode hM, e₁, decodeNat_eq_of_decode hC,
    natsRaw_eq hJ, countCheck_codes,
    allF_decode (Q := fun j => decide (j < ws.length)) hJ (fun j jj hj => by
      rw [idxOkRaw, frameLt_decode hW, decodeNat_eq_of_decode hj]),
    all2_decode hJ hV (fun j v jj vv hj hv => weightOkRaw_eq hW hj hv),
    all2_decode hJ hCols (fun j col jj cs hj hcol => colOkRaw_eq hR hj hcol),
    all2_decode (Q := fun cs t => decide ((pick cs M).sum = t) && decide (n ≤ t)) hCols hTs
      (fun col T cs t hcol hT => by rw [countOkRaw_eq hM hcol hT, decodeNat_eq_of_decode hn]),
    sumRaw_eq hV, frameMarks_of_decode hV,
    Cslib.Complexity.SSVerifierSum.pick_all _ _ le_rfl, e₂, decodeNat_eq_of_decode hWt]

private theorem verify_of_decode {x w : List Bool} {i : Instance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := Instance) x = none) (w : List Bool) : verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polySum {t xs mask : List Bool → List Bool} (ht : IsPolyTime t)
    (hxs : IsPolyTime xs) (hm : IsPolyTime mask) :
    IsPolyTime fun s => sumRaw (t s) (xs s) (mask s) := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  exact (polyPair (polyAppend ((ht.comp hn).comp polyDelimit)
    (hxs.comp (polyFrameMap natStep natFinish none))) hm).comp
    Cslib.Complexity.Karp.isPolyTime_ssCheck

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have ha := hA.comp hF
  have hb := hA.comp hA
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hNil := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst ([] : List Bool)
  have hTrue : IsPolyTime fun s => trueRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyHead (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true])
  have hRowOk : IsPolyTime fun s => rowOkRaw (firstFrame s) (afterFrame s) :=
    polyAll2 hTrue hNil hA hF
  have hIdxOk : IsPolyTime fun s => idxOkRaw (firstFrame s) (afterFrame s) := polyFrameLt hA hF
  have hWeightOk : IsPolyTime fun s =>
      weightOkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyNatEq hb (polyFrameAt ha hF)
  have hEntryOk : IsPolyTime fun s =>
      entryOkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyNatEq hb (polyFrameAt hF ha)
  have hColOk : IsPolyTime fun s =>
      colOkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyAll2 hEntryOk ha hF hb
  have hCountOk : IsPolyTime fun s =>
      countOkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.and (polySum hb ha ((hF.comp hF).comp hu))
      (polyNotB (polyNatLt hb (hF.comp hA)))
  have hn := hX.comp hF
  have hR := (hX.comp hA).comp hF
  have hWts := ((hX.comp hA).comp hA).comp hF
  have hk := (((hX.comp hA).comp hA).comp hA).comp hF
  have hτ := ((hX.comp hA).comp hA).comp hA |>.comp hA
  have hM := hW.comp hF
  have hC := (hW.comp hA).comp hF
  have hJ := ((hW.comp hA).comp hA).comp hF
  have hCols := (((hW.comp hA).comp hA).comp hA).comp hF
  have hTs := ((((hW.comp hA).comp hA).comp hA).comp hA).comp hF
  have hV := (((((hW.comp hA).comp hA).comp hA).comp hA).comp hA).comp hF
  have hTot := (((((hW.comp hA).comp hA).comp hA).comp hA).comp hA).comp hA
  have hMarks : IsPolyTime (marks (delimit [true])) := polyBlocks _ _ _
  have hFrameMarks : IsPolyTime frameMarks := polyScan marksStep (fun _ => []) false
  have hCount : IsPolyTime fun s =>
      Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck false
        (natsRaw (idxR (W s))) [true, true] :=
    (polyPair (hJ.comp (polyFrameMap natStep natFinish none))
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true, true])).comp
      (Cslib.Complexity.PolynomialEncoding.FrameCount.isPolyTime_countCheck false)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (polyAllF hRowOk hWts hR) (polyAll2 hTrue hNil hM hR))
      (polySum hC (hR.comp hMarks) (hM.comp hu)))
      (polyNotB (polyNatLt hk hC))) hCount)
      (polyAllF hIdxOk hWts hJ)) (polyAll2 hWeightOk hWts hJ hV))
      (polyAll2 hColOk hR hJ hCols)) (polyAll2 hCountOk (polyPack hM hn) hCols hTs))
      (polySum hTot hV (hV.comp hFrameMarks))) (polyNotB (polyNatLt hTot hτ))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable Instance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_nat))
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_bool) (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
          (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
            (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat)))))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### The certificate is short -/

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem length_encode_list_le {α : Type} [BitstringEncoding α] (l : List α) (m : ℕ)
    (h : ∀ a ∈ l, (bitEncode a).length ≤ m) : (bitEncode l).length ≤ l.length * (2 * m + 1) := by
  induction l with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul]
    rfl
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have hl := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_cons]
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

-- A payload is no longer than the frames it is one of.
private theorem length_le_of_mem_frames {ps : List (List Bool)} {q : List Bool} (h : q ∈ ps) :
    q.length ≤ (ps.map delimit).flatten.length := by
  induction ps with
  | nil => simp at h
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h
      omega

private theorem exists_of_forall₂ {X Y : Type} {P : X → Y → Prop} {l₁ : List X} {l₂ : List Y}
    (h : List.Forall₂ P l₁ l₂) {b : Y} (hb : b ∈ l₂) : ∃ a ∈ l₁, P a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, hP⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hP⟩

-- The numbers of a decoded list have at most one more bit than the list's encoding.
private theorem size_le_of_decode {r : List Bool} {as : List ℕ} (h : bitDecode r = some as) :
    ∀ a ∈ as, a.size ≤ r.length + 1 := by
  obtain ⟨ps, rfl, hf⟩ := frames_of_decode h
  intro a ha
  obtain ⟨q, hq, hqa⟩ := exists_of_forall₂ hf ha
  rw [← decodeNat_eq_of_decode hqa]
  have := size_decodeNat_le q
  have := length_le_of_mem_frames hq
  omega

private theorem size_le_of_decode_rows {r : List Bool} {R : List (List ℕ)}
    (h : bitDecode r = some R) : ∀ row ∈ R, ∀ a ∈ row, a.size ≤ r.length + 1 := by
  obtain ⟨ps, rfl, hf⟩ := frames_of_decode h
  intro row hrow a ha
  obtain ⟨q, hq, hqr⟩ := exists_of_forall₂ hf hrow
  have := size_le_of_decode hqr a ha
  have := length_le_of_mem_frames hq
  omega

-- On an encoding `x` of an instance, the instance has at most `|x|` rows and weights, and its
-- entries and weights have at most `|x| + 1` bits.
private theorem raw_bounds {x : List Bool} {i : Instance} (hx : bitDecode x = some i) :
    i.2.1.length ≤ x.length ∧ i.2.2.1.length ≤ x.length ∧
      (∀ row ∈ i.2.1, ∀ a ∈ row, a.size ≤ x.length + 1) ∧
      (∀ a ∈ i.2.2.1, a.size ≤ x.length + 1) := by
  obtain ⟨n, R, w, k, τ⟩ := i
  obtain ⟨np, r₁, rfl, -, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Rp, r₂, rfl, hRp, hr₂⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  obtain ⟨wp, r₃, rfl, hwp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₂
  have hRl := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hRp
  have hwl := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hwp
  have hRs := size_le_of_decode_rows hRp
  have hws := size_le_of_decode hwp
  simp only [List.length_append, length_delimit]
  refine ⟨by omega, by omega, fun row hr a ha => (hRs row hr a ha).trans (by omega),
    fun a ha => (hws a ha).trans (by omega)⟩

-- A sum of fewer than `2 ^ Y` numbers of at most `Y` bits has at most `2 Y` bits.
private theorem size_sum_le {l : List ℕ} {Y : ℕ} (hl : l.length < 2 ^ Y)
    (h : ∀ a ∈ l, a.size ≤ Y) : l.sum.size ≤ 2 * Y := by
  rw [Nat.size_le]
  have h' : ∀ a ∈ l, a ≤ 2 ^ Y := fun a ha => (Nat.size_le.1 (h a ha)).le
  have := List.sum_le_length_nsmul l (2 ^ Y) h'
  rw [smul_eq_mul] at this
  calc l.sum ≤ l.length * 2 ^ Y := this
    _ < 2 ^ Y * 2 ^ Y := Nat.mul_lt_mul_of_pos_right hl (by positivity)
    _ = 2 ^ (2 * Y) := by rw [← pow_add, two_mul]

-- The entry of a row at an index has at most `|x| + 1` bits.
private theorem size_getD_le {l : List ℕ} {Y : ℕ} (h : ∀ a ∈ l, a.size ≤ Y) (j : ℕ) :
    (l.getD j 0).size ≤ Y := by
  by_cases hj : j < l.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact h _ (List.getElem_mem hj)
  · rw [List.getD_eq_default _ _ (by omega)]
    simp

/-- The certificate of a mask as long as the rows has at most `60 (|x| + 1)³` bits on an
encoding `x` of the instance. -/
private theorem length_certOf_le {x : List Bool} {i : Instance} (hx : bitDecode x = some i)
    {M : List Bool} (hM : M.length = i.2.1.length) :
    (bitEncode (certOf i M)).length ≤ 60 * (x.length + 1) ^ 3 := by
  obtain ⟨hRl, hwl, hRs, hws⟩ := raw_bounds hx
  obtain ⟨n, R, w, k, τ⟩ := i
  dsimp only at hRl hwl hRs hws hM
  set Y := x.length + 1 with hY
  have hxY : x.length < 2 ^ Y := Nat.lt_two_pow_self.trans_le' (by omega)
  have hJl : ((List.range w.length).filter fun e =>
      n ≤ ((select R M).map fun row => row.getD e 0).sum).length ≤ x.length := by
    have := (List.filter_sublist (l := List.range w.length)
      (p := fun e => decide (n ≤ ((select R M).map fun row => row.getD e 0).sum))).length_le
    simp only [List.length_range] at this
    omega
  set J := (List.range w.length).filter fun e =>
    n ≤ ((select R M).map fun row => row.getD e 0).sum with hJdef
  have hJs : ∀ j ∈ J, j.size ≤ Y := fun j hj =>
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans
      (by have := List.mem_range.1 (List.mem_filter.1 hj).1; omega)
  have hsubl : (select R M).length ≤ x.length := (select_sublist R M).length_le.trans hRl
  have hentry : ∀ row ∈ R, ∀ j : ℕ, (row.getD j 0).size ≤ Y := fun row hr j =>
    size_getD_le (hRs row hr) j
  have hT : ∀ j : ℕ, (((select R M).map fun row : List ℕ => row.getD j 0).sum).size ≤ 2 * Y :=
    fun j =>
    size_sum_le (by simp; omega) fun a ha => by
      obtain ⟨row, hrow, rfl⟩ := List.mem_map.1 ha
      exact hentry row ((select_sublist R M).subset hrow) j
  have hWs : ((J.map fun j => w.getD j 0).sum).size ≤ 2 * Y :=
    size_sum_le (by simp; omega) fun a ha => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
      exact size_getD_le hws j
  have eM := length_encode_list_le M 1 fun b _ => le_refl (bitEncode b).length
  have eJ := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le J Y hJs
  have eCols := length_encode_list_le (J.map fun j => R.map fun row => row.getD j 0)
    (x.length * (2 * Y + 1)) fun col hcol => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hcol
      have := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le
        (R.map fun row => row.getD j 0) Y fun a ha => by
          obtain ⟨row, hrow, rfl⟩ := List.mem_map.1 ha
          exact hentry row hrow j
      simp only [List.length_map] at this
      exact this.trans (Nat.mul_le_mul_right _ hRl)
  have eTs := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le
    (J.map fun j => ((select R M).map fun row => row.getD j 0).sum) (2 * Y) fun a ha => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
      exact hT j
  have eV := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le
    (J.map fun j => w.getD j 0) Y fun a ha => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
      exact size_getD_le hws j
  have hCs : (select R M).length.size ≤ x.length :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans hsubl
  simp only [List.length_map] at eCols eTs eV
  change (delimit (bitEncode M) ++ (delimit (bitEncode (select R M).length) ++
    (delimit (bitEncode J) ++
    (delimit (bitEncode (J.map fun j => R.map fun row : List ℕ => row.getD j 0)) ++
    (delimit (bitEncode (J.map fun j => ((select R M).map fun row : List ℕ => row.getD j 0).sum)) ++
    (delimit (bitEncode (J.map fun j => w.getD j 0)) ++
    bitEncode (J.map fun j => w.getD j 0).sum)))))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have h₁ : M.length * (2 * 1 + 1) ≤ 3 * Y := by rw [hM]; omega
  have h₂ : J.length * (2 * Y + 1) ≤ Y * (2 * Y + 1) := Nat.mul_le_mul_right _ (by omega)
  have h₃ : J.length * (2 * (x.length * (2 * Y + 1)) + 1) ≤ Y * (2 * (Y * (2 * Y + 1)) + 1) :=
    Nat.mul_le_mul (by omega) (by gcongr; omega)
  have h₄ : J.length * (2 * (2 * Y) + 1) ≤ Y * (2 * (2 * Y) + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hpoly : 10 * Y + 4 * (Y * (2 * Y + 1)) + 2 * (Y * (2 * (Y * (2 * Y + 1)) + 1)) +
      2 * (Y * (2 * (2 * Y) + 1)) + 6 ≤ 60 * Y ^ 3 := by
    have hY1 : 1 ≤ Y := by omega
    have hY2 : Y ≤ Y ^ 2 := by nlinarith
    have hY3 : Y ^ 2 ≤ Y ^ 3 := by nlinarith
    nlinarith
  omega

/-- **MAXIMUM n-TIMES COVERAGE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem maxNTimesCoverage_mem_NP :
    maxNTimesCoverageDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 60 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none =>
    simp [maxNTimesCoverageDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [maxNTimesCoverageDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hwf, sub, hsub, hk, hτ⟩
      obtain ⟨M, hM, rfl⟩ := exists_select hsub
      refine ⟨bitEncode (certOf i M), ?_, ?_⟩
      · simpa using length_certOf_le hx hM
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hwf hM hk hτ
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.MaxNTimesCoverage
