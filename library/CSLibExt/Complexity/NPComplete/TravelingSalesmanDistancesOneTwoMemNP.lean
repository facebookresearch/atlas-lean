/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TravelingSalesmanDistancesOneTwoDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Rotate
import Mathlib.Data.List.Sort

/-!
# TRAVELING SALESMAN with distances 1 and 2 belongs to NP

The certificate gives a tour and two auxiliary lists. An increasing list of `n` indices below
`n` supplies the loop indices for checking the matrix and coverage by the tour. The other list
records the cost of each edge in unary, as a list of that length. At each index we check this
length against the matrix entry for the tour and its one-step rotation. Removing the outer
framing then adds the costs: the number of remaining frames is compared with the binary bound.
The unary lists need at most two marks per edge, including for the return to the first city.

All loops run over frames, not up to a binary input value. The checks use decoded values even
when the input is not canonically encoded.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TravelingSalesmanDistancesOneTwo

open MetaMathlibExt Computability BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Certificate := List ℕ × List ℕ × List (List ℕ)

/-! ### Reading the indices, the successor cities, and the unary costs -/

-- Append a sentinel before dropping the first frame. With the first payload as sentinel
-- this rotates a tour; with `n` it supplies the strict upper bound on the last index.
private def following (s last : List Bool) := afterFrame (s ++ delimit last)

private theorem following_decode {s : List Bool} {l : List ℕ} (h : bitDecode s = some l)
    (last : List Bool) :
    bitDecode (following s last) = some (l ++ [decodeNat last]).tail := by
  rw [decode_list_nat] at h ⊢
  obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [blocks_decode_sound hp, following]
  cases ps with
  | nil =>
    have he := afterFrame_delimit last []
    simp only [List.append_nil] at he
    simp [he, undelimitBlocks, undelimitBlocksAux]
  | cons p ps =>
    have he : (ps.map delimit).flatten ++ delimit last = ((ps ++ [last]).map delimit).flatten := by
      simp
    rw [List.map_cons, List.flatten_cons, List.append_assoc, afterFrame_delimit, he,
      undelimitBlocks_flatten_delimit]
    simp

private theorem rotate_decode {s : List Bool} {t : List ℕ} (h : bitDecode s = some t) :
    bitDecode (following s (firstFrame s)) = some (t.rotate 1) := by
  rw [following_decode h]
  rw [decode_list_nat] at h
  obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  cases ps with
  | nil => simp
  | cons p ps =>
    rw [blocks_decode_sound hp]
    simp [List.rotate_cons_succ]

private theorem read_city {s : List Bool} {t : List ℕ} (h : bitDecode s = some t)
    (j : List Bool) : decodeNat (frameAt j s) = t.getD (decodeNat j) 0 := by
  rw [decode_list_nat] at h
  obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [frameAt, hp]
  exact (List.getD_map ps [] decodeNat).symm

private def entry (w a b : List Bool) := frameAt b (frameAt a w)

private theorem read_entry {w : List Bool} {rows : List (List ℕ)}
    (h : bitDecode w = some rows) (a b : List Bool) :
    decodeNat (entry w a b) = (rows.getD (decodeNat a) []).getD (decodeNat b) 0 := by
  by_cases ha : decodeNat a < rows.length
  · rw [entry, read_city (frameAt_decode h ha), List.getD_eq_getElem _ _ ha]
  · have hl := frameLt_decode h a
    unfold frameLt at hl
    rw [List.getD_eq_default _ _ (not_lt.mp ha)]
    cases hp : undelimitBlocks w with
    | none => simp only [entry, frameAt, hp]; rfl
    | some ps =>
      have hn : ps.length ≤ decodeNat a := by simpa [hp, ha] using hl
      simp only [entry, frameAt, hp, List.getD_eq_default _ _ hn]
      rfl

-- Removing the outer delimiters concatenates the unary lists, even if their elements
-- have noncanonical encodings. Only the lengths of the lists matter.
private theorem costs_decode {s : List Bool} {ds : List (List ℕ)} (h : bitDecode s = some ds) :
    bitDecode (unframeBits s) = some ds.flatten := by
  change (undelimitBlocks s).bind (List.mapM bitDecode) = some ds at h
  obtain ⟨ps, hp, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [blocks_decode_sound hp, decode_list_nat]
  clear hp h
  replace hm := List.mapM_eq_some_iff_forall₂.mp hm
  induction hm with
  | nil => simp [unframeBits, undelimitBlocks, undelimitBlocksAux]
  | @cons p d ps ds hd _ ih =>
    rw [decode_list_nat] at hd
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hd
    obtain ⟨r, hr, hr'⟩ := Option.map_eq_some_iff.mp ih
    have he (z : List Bool) : z.flatMap (fun b => [b]) = z := by
      induction z with
      | nil => rfl
      | cons b z ih => simp [ih]
    unfold unframeBits at hr
    simp only [List.map_cons, List.flatten_cons, unframeBits, blocks_frame, he, List.nil_append,
      List.append_nil]
    rw [blocks_decode_sound hq, blocks_decode_sound hr, ← List.flatten_append, ← List.map_append,
      undelimitBlocks_flatten_delimit, Option.map_some, List.map_append, hr']

/-! ### The index list and the tour -/

private def increasing (n l : List Bool) : Bool :=
  frameCountEq n l && all2 (fun _ a b => decide (decodeNat a < decodeNat b)) [] l (following l n)

private theorem increasing_iff {l : List Bool} {js : List ℕ} (h : bitDecode l = some js)
    (n : List Bool) : increasing n l = true ↔ js = List.range (decodeNat n) := by
  rw [increasing, frameCountEq_decode h, all2_decode h (following_decode h n)
    (Q := fun a b => decide (a < b)) (fun _ _ _ _ ha hb => by
      rw [← (Option.some.inj ha : decodeNat _ = _), ← (Option.some.inj hb : decodeNat _ = _)])]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hlen, heq, hlt⟩
    have hp : (js ++ [decodeNat n]).Pairwise (· < ·) := by
      rw [← List.isChain_iff_pairwise, List.isChain_iff_forall₂, List.dropLast_concat]
      exact List.forall₂_iff_zip.mpr ⟨heq, fun {a b} hab => hlt (a, b) hab⟩
    obtain ⟨hs, -, hb⟩ := List.pairwise_append.mp hp
    have hsub : js ⊆ List.range (decodeNat n) := fun _ ha =>
      List.mem_range.mpr (hb _ ha _ (by simp))
    exact List.Perm.eq_of_pairwise' hs List.pairwise_lt_range
      ((hs.nodup.subperm hsub).perm_of_length_le (by simp [hlen]))
  · intro hj
    subst js
    have hp : (List.range (decodeNat n) ++ [decodeNat n]).IsChain (· < ·) := by
      rw [← List.range_succ, List.isChain_iff_pairwise]
      exact List.pairwise_lt_range
    rw [List.isChain_iff_forall₂, List.dropLast_concat, List.forall₂_iff_zip] at hp
    exact ⟨List.length_range, hp.1, fun p hmem => hp.2 hmem⟩

private theorem tour_perm {n : ℕ} {t : List ℕ} (hl : t.length = n)
    (hc : ∀ v < n, v ∈ t) : (List.range n).Perm t := by
  have hsub : List.range n ⊆ t := fun _ hv => hc _ (List.mem_range.mp hv)
  exact (List.nodup_range.subperm hsub).perm_of_length_le (by simp [hl])

private def covers (l t : List Bool) : Bool :=
  allF (fun tour a => anyF (fun x y => decide (decodeNat x = decodeNat y)) a tour) t l

private theorem covers_iff {l t : List Bool} {n : ℕ} {tour : List ℕ}
    (hl : bitDecode l = some (List.range n)) (ht : bitDecode t = some tour) :
    covers l t = true ↔ ∀ v < n, v ∈ tour := by
  rw [covers, allF_decode hl (Q := fun a => tour.any fun b => decide (a = b))]
  · simp [List.all_eq_true, List.any_eq_true]
  · intro a v hv
    rw [anyF_decode ht (Q := fun b => decide (v = b))]
    intro b u hu
    rw [(Option.some.inj hv : decodeNat a = v), (Option.some.inj hu : decodeNat b = u)]

/-! ### The distance matrix -/

private def distance (rows : List (List ℕ)) (a b : ℕ) := (rows.getD a []).getD b 0

private def validPair (rows : List (List ℕ)) (a b : ℕ) : Bool :=
  decide (distance rows a b = distance rows b a) &&
    if a = b then decide (distance rows a b = 0)
    else decide (distance rows a b = 1) || decide (distance rows a b = 2)

private def pairCheck (c b : List Bool) : Bool :=
  let a := firstFrame c
  let w := afterFrame c
  let d := entry w a b
  decide (decodeNat d = decodeNat (entry w b a)) &&
    if decide (decodeNat a = decodeNat b) then decide (decodeNat d = decodeNat [])
    else decide (decodeNat d = decodeNat [true]) || decide (decodeNat d = decodeNat [false, true])

private def matrixCheck (n w l : List Bool) : Bool :=
  frameCountEq n w && allF frameCountEq n w &&
    allF (fun c a => allF pairCheck (delimit a ++ afterFrame c) (firstFrame c)) (delimit l ++ w) l

private theorem matrixCheck_iff {w l : List Bool} {rows : List (List ℕ)} {n B : ℕ}
    (hw : bitDecode w = some rows) (hl : bitDecode l = some (List.range n))
    (m : List Bool) (hm : decodeNat m = n) (hn : 0 < n) (hB : 0 < B) :
    matrixCheck m w l = true ↔ WellFormed (n, rows, B) := by
  have hp (a v) (hv : bitDecode (α := ℕ) a = some v) :
      allF pairCheck (delimit a ++ w) l = (List.range n).all (validPair rows v) := by
    apply allF_decode hl
    intro b u hu
    simp only [pairCheck, firstFrame_delimit, afterFrame_delimit, read_entry hw,
      (Option.some.inj hv : decodeNat a = v), (Option.some.inj hu : decodeNat b = u),
      decide_eq_true_eq, validPair, distance]
    rfl
  rw [matrixCheck, frameCountEq_decode hw, allF_decode hw
    (Q := fun r => decide (r.length = decodeNat m)) (fun _ _ hr => frameCountEq_decode hr m),
    allF_decode hl (Q := fun v => (List.range n).all (validPair rows v)) (fun a v hv => by
      rw [firstFrame_delimit, afterFrame_delimit, hp a v hv])]
  simp only [hm, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    validPair, distance, WellFormed, Tsp.WellFormed, hn, hB, true_and, and_true]
  constructor
  · rintro ⟨⟨hr, hs⟩, h⟩
    refine ⟨⟨hr, hs, fun a ha b hb => of_decide_eq_true (h a ha b hb).1, fun a ha => ?_⟩,
      fun a ha b hb he => ?_⟩
    · simpa using (h a ha a ha).2
    · simpa [he] using (h a ha b hb).2
  · rintro ⟨⟨hr, hs, hsym, hz⟩, hd⟩
    refine ⟨⟨hr, hs⟩, fun a ha b hb => ⟨decide_eq_true (hsym a ha b hb), ?_⟩⟩
    by_cases he : a = b
    · subst b
      simpa using hz a ha
    · simpa [he] using hd a ha b hb he

/-! ### The cost of the cycle -/

private def edge (rows : List (List ℕ)) (tour : List ℕ) (j : ℕ) : ℕ :=
  distance rows (tour.getD j 0) ((tour.rotate 1).getD j 0)

private theorem tourLength_eq (rows : List (List ℕ)) (tour : List ℕ) :
    Tsp.TourLength rows tour = ((List.range tour.length).map (edge rows tour)).sum := by
  unfold Tsp.TourLength
  congr 1
  apply List.map_congr_left
  intro j hj
  have hj' := List.mem_range.mp hj
  have hm : (j + 1) % tour.length < tour.length := Nat.mod_lt _ (by omega)
  have hr : j < (tour.rotate 1).length := by simpa using hj'
  rw [edge, distance, List.getD_eq_getElem _ _ hr, List.getElem_rotate, List.getD_eq_getElem _ _ hm]

private def edgeCheck (c j d : List Bool) : Bool :=
  let t := afterFrame c
  frameCountEq (entry (firstFrame c) (frameAt j t) (frameAt j (following t (firstFrame t)))) d

private def costCheck (w t l costs bound : List Bool) : Bool :=
  all2 edgeCheck (delimit w ++ t) l costs && !frameLt bound (unframeBits costs)

private theorem costCheck_iff {w t l costs : List Bool} {rows ds : List (List ℕ)}
    {tour : List ℕ} {n : ℕ} (hw : bitDecode w = some rows) (ht : bitDecode t = some tour)
    (hl : bitDecode l = some (List.range n)) (hc : bitDecode costs = some ds)
    (bound : List Bool) : costCheck w t l costs bound = true ↔
      (List.range n).map (edge rows tour) = ds.map List.length ∧
      ds.flatten.length ≤ decodeNat bound := by
  have hd (j d i a) (hi : bitDecode (α := ℕ) j = some i) (ha : bitDecode (α := List ℕ) d = some a) :
      edgeCheck (delimit w ++ t) j d = decide (a.length = edge rows tour i) := by
    simp only [edgeCheck, firstFrame_delimit, afterFrame_delimit, frameCountEq_decode ha,
      read_entry hw, read_city ht, read_city (rotate_decode ht),
      (Option.some.inj hi : decodeNat j = i), edge, distance]
    rfl
  rw [costCheck, all2_decode hl hc (Q := fun i a => decide (a.length = edge rows tour i)) hd,
    frameLt_decode (costs_decode hc) bound, ← List.forall₂_eq_eq_eq (α := ℕ),
    List.forall₂_map_right_iff, List.forall₂_map_left_iff, List.forall₂_iff_zip]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt]
  exact and_congr (and_congr_right fun _ =>
    ⟨fun h {i a} hi => (h (i, a) hi).symm, fun h p hp => (h hp).symm⟩) Iff.rfl

/-! ### The verifier on raw bit strings -/

private def check (x y : List Bool) : Bool :=
  let n := firstFrame x
  let w := firstFrame (afterFrame x)
  let bound := afterFrame (afterFrame x)
  let l := firstFrame y
  let t := firstFrame (afterFrame y)
  let costs := afterFrame (afterFrame y)
  decide (decodeNat [] < decodeNat n) && (decide (decodeNat [] < decodeNat bound) &&
    (increasing n l && (matrixCheck n w l && (frameCountEq n t &&
      (covers l t && costCheck w t l costs bound)))))

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := Tsp.TspInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && check q.1 q.2

private theorem verify_iff {x y : List Bool} {n B : ℕ} {rows ds : List (List ℕ)}
    {js tour : List ℕ} (hx : bitDecode x = some (n, rows, B))
    (hy : bitDecode y = some (js, tour, ds)) :
    verify (x, y) = true ↔ WellFormed (n, rows, B) ∧ js = List.range n ∧ tour.length = n ∧
      (∀ v < n, v ∈ tour) ∧ (List.range n).map (edge rows tour) = ds.map List.length ∧
      ds.flatten.length ≤ B := by
  obtain ⟨hm, hr⟩ := decode_pair_fields hx
  obtain ⟨hw, hb⟩ := decode_pair_fields hr
  obtain ⟨hl, hc⟩ := decode_pair_fields hy
  obtain ⟨ht, hd⟩ := decode_pair_fields hc
  have em : decodeNat (firstFrame x) = n := Option.some.inj hm
  have eb : decodeNat (afterFrame (afterFrame x)) = B := Option.some.inj hb
  simp only [verify, hx, hy, Option.isSome_some, Bool.true_and, check, Bool.and_eq_true,
    decide_eq_true_eq, increasing_iff hl, frameCountEq_decode ht, em, eb,
    show decodeNat [] = 0 from rfl]
  constructor
  · rintro ⟨hn, hB, rfl, hM, hlen, hcov, hcost⟩
    rw [costCheck_iff hw ht hl hd, eb] at hcost
    exact ⟨(matrixCheck_iff hw hl _ em hn hB).mp hM, rfl, hlen,
      (covers_iff hl ht).mp hcov, hcost⟩
  · rintro ⟨hM, rfl, hlen, hcov, hcost⟩
    refine ⟨hM.1.1, hM.2.2, rfl, (matrixCheck_iff hw hl _ em hM.1.1 hM.2.2).mpr hM, hlen,
      (covers_iff hl ht).mpr hcov, ?_⟩
    rw [costCheck_iff hw ht hl hd, eb]
    exact hcost

/-! ### Polynomial running time -/

private theorem polyFollowing {f g : List Bool → List Bool} (hf : IsPolyTime f)
    (hg : IsPolyTime g) : IsPolyTime fun s => following (f s) (g s) :=
  (polyAppend hf (hg.comp polyDelimit)).comp polyAfterFrame

private theorem polyMatrixCheck {n w l : List Bool → List Bool} (hn : IsPolyTime n)
    (hw : IsPolyTime w) (hl : IsPolyTime l) :
    IsPolyTime fun s => matrixCheck (n s) (w s) (l s) := by
  have ha := polyFirstFrame.comp polyFirstFrame
  have hr := polyFirstFrame.comp polyAfterFrame
  have hb := polyAfterFrame
  have hd := polyFrameAt hb (polyFrameAt ha hr)
  have hp : IsPolyTime fun s => pairCheck (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq hd (polyFrameAt ha (polyFrameAt hb hr)))
      (polyIteB (polyNatEq ha hb) (polyNatEq hd (polyConst []))
        (combine Bool.or (polyNatEq hd (polyConst [true]))
          (polyNatEq hd (polyConst [false, true]))))
  have hrow : IsPolyTime fun s => allF pairCheck
      (delimit (afterFrame s) ++ afterFrame (firstFrame s)) (firstFrame (firstFrame s)) :=
    polyAllF hp (polyPack hb hr) ha
  exact combine Bool.and (combine Bool.and (polyFrameCountEq hn hw)
    (polyAllF (P := frameCountEq) (polyFrameCountEq polyFirstFrame hb) hn hw))
    (polyAllF (P := fun c a => allF pairCheck (delimit a ++ afterFrame c) (firstFrame c))
      hrow (polyPack hl hw) hl)

private theorem polyCheck {x y : List Bool → List Bool} (hx : IsPolyTime x)
    (hy : IsPolyTime y) : IsPolyTime fun s => check (x s) (y s) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hn := hx.comp hf
  have hw := (hx.comp ha).comp hf
  have hb := (hx.comp ha).comp ha
  have hl := hy.comp hf
  have ht := (hy.comp ha).comp hf
  have hc := (hy.comp ha).comp ha
  have hi : IsPolyTime fun s => increasing (firstFrame (x s)) (firstFrame (y s)) :=
    combine Bool.and (polyFrameCountEq hn hl)
      (polyAll2 (P := fun _ a b => decide (decodeNat a < decodeNat b))
        (polyNatLt (ha.comp hf) (ha.comp ha)) (polyConst []) hl (polyFollowing hl hn))
  have hcov : IsPolyTime fun s => covers (firstFrame (y s)) (firstFrame (afterFrame (y s))) :=
    polyAllF (P := fun tour a => anyF (fun u v => decide (decodeNat u = decodeNat v)) a tour)
      (polyAnyF (P := fun u v => decide (decodeNat u = decodeNat v)) (polyNatEq hf ha) ha hf) ht hl
  have hj := ha.comp hf
  have hT := hf.comp ha
  have hEdge : IsPolyTime fun s => edgeCheck (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyFrameCountEq (polyFrameAt (polyFrameAt hj (polyFollowing hT (hT.comp hf)))
      (polyFrameAt (polyFrameAt hj hT) (hf.comp hf))) (ha.comp ha)
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  exact combine Bool.and (polyNatLt (polyConst []) hn)
    (combine Bool.and (polyNatLt (polyConst []) hb)
      (combine Bool.and hi (combine Bool.and (polyMatrixCheck hn hw hl)
        (combine Bool.and (polyFrameCountEq hn ht) (combine Bool.and hcov
          (combine Bool.and (polyAll2 hEdge (polyPack hw ht) hl hc)
            (polyNotB (polyFrameLt hb (hc.comp hu)))))))))

private theorem polyVerify : IsPolyTime verify := by
  have hnum := polyDecodable_nat
  have hlist := polyDecodable_list hnum
  have hrows := polyDecodable_list hlist
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hy := polyAfterFrame.comp hu
  have hinst := polyDecodable_prod hnum (polyDecodable_prod hrows hnum)
  have hcert := polyDecodable_prod hlist (polyDecodable_prod hlist hrows)
  refine polyFromRaw (combine Bool.and (combine Bool.and (hinst _ hx) (hcert _ hy))
    (polyCheck hx hy)) ?_
  rintro ⟨x, y⟩
  simp only [Function.comp_apply, show bitEncode (x, y) = delimit (bitEncode x) ++ bitEncode y
    from rfl, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

/-! ### Size of a certificate -/

private def marksFor (d : ℕ) := List.replicate d (0 : ℕ)

private theorem marks_length (costs : List ℕ) (h : ∀ d ∈ costs, d ≤ 2) :
    (bitEncode (costs.map marksFor)).length ≤ 5 * costs.length := by
  induction costs with
  | nil => exact le_refl 0
  | cons d ds ih =>
    have hd := h d List.mem_cons_self
    have ht := ih fun e he => h e (List.mem_cons_of_mem _ he)
    have hm : (bitEncode (marksFor d)).length ≤ 2 := by
      interval_cases d <;> decide
    change (delimit (bitEncode (marksFor d)) ++ bitEncode (ds.map marksFor)).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons]
    omega

private theorem short_certificate {x : List Bool} {n B : ℕ} {rows : List (List ℕ)}
    (hx : bitDecode x = some (n, rows, B)) (hw : WellFormed (n, rows, B))
    {tour : List ℕ} (hl : tour.length = n) (hc : ∀ v < n, v ∈ tour) :
    (bitEncode (List.range n, tour, ((List.range n).map (edge rows tour)).map marksFor)).length
      ≤ 10 * (x.length + 1) ^ 2 := by
  have hn : n ≤ x.length := le_trans hw.1.2.1.symm.le (decoded_middle_list_length_le hx)
  have hv : ∀ a ∈ tour, a < n := fun _ ha => List.mem_range.mp ((tour_perm hl hc).mem_iff.mpr ha)
  have hcost : ∀ d ∈ (List.range n).map (edge rows tour), d ≤ 2 := by
    intro d hd
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hd
    have hj' : j < tour.length := hl.symm ▸ List.mem_range.mp hj
    have hr : j < (tour.rotate 1).length := by simpa using hj'
    have ha : tour.getD j 0 < n := by
      rw [List.getD_eq_getElem _ _ hj']
      exact hv _ (List.getElem_mem hj')
    have hb : (tour.rotate 1).getD j 0 < n := by
      rw [List.getD_eq_getElem _ _ hr]
      exact hv _ (List.mem_rotate.mp (List.getElem_mem hr))
    unfold edge distance
    by_cases he : tour.getD j 0 = (tour.rotate 1).getD j 0
    · rw [he, hw.1.2.2.2.2 _ hb]
      decide
    · rcases hw.2.1 _ ha _ hb he with h | h
      · rw [h]
        decide
      · rw [h]
  have hj := bounded_nat_list_encode_length_le (List.range n) n (by simp)
    (fun _ h => List.mem_range.mp h)
  have ht := bounded_nat_list_encode_length_le tour n hl.le hv
  have hd := marks_length _ hcost
  rw [List.length_map, List.length_range] at hd
  let ds := ((List.range n).map (edge rows tour)).map marksFor
  change (delimit (bitEncode (List.range n)) ++ (delimit (bitEncode tour) ++
    bitEncode ds)).length ≤ _
  simp only [List.length_append, length_delimit]
  refine le_trans ?_ (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left (Nat.add_le_add_right hn 1) 2))
  unfold ds
  ring_nf at hj ht ⊢
  omega

/-- **TRAVELING SALESMAN belongs to NP with distances 1 and 2.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem travelingSalesmanDistancesOneTwo_mem_NP :
    travelingSalesmanDistancesOneTwoDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 10 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Tsp.TspInstance) x with
  | none => simp [travelingSalesmanDistancesOneTwoDec, hx, verify]
  | some i =>
    obtain ⟨n, rows, B⟩ := i
    simp only [travelingSalesmanDistancesOneTwoDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, tour, -, hl, hc, hcost⟩
      let ds := ((List.range n).map (edge rows tour)).map marksFor
      refine ⟨bitEncode (List.range n, tour, ds), by simpa [ds] using short_certificate hx hw hl hc,
        (verify_iff hx (bitDecode_bitEncode _)).mpr ⟨hw, rfl, hl, hc, ?_, ?_⟩⟩
      · simp [ds, List.map_map, Function.comp_def, marksFor]
      · change Tsp.TourLength rows tour ≤ B at hcost
        rw [tourLength_eq, hl] at hcost
        simpa [ds, List.length_flatten, List.map_map, Function.comp_def, marksFor] using hcost
    · rintro ⟨y, -, hy⟩
      cases hc : bitDecode (α := Certificate) y with
      | none => simp [verify, hc] at hy
      | some c =>
        obtain ⟨js, tour, ds⟩ := c
        obtain ⟨hw, -, hl, hcov, hedges, hbound⟩ := (verify_iff hx hc).mp hy
        refine ⟨hw, tour, (tour_perm hl hcov).nodup_iff.mp List.nodup_range, hl, hcov, ?_⟩
        change Tsp.TourLength rows tour ≤ B
        rw [tourLength_eq, hl, hedges, ← List.length_flatten]
        exact hbound

end MetaMathlibExt.Complexity.NPComplete.TravelingSalesmanDistancesOneTwo
