/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CenterStringEditDistanceDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Algorithms.Lean.DynamicProgramming.EditDistance.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Infix
import Mathlib.Data.List.ProdSigma

/-!
# CENTER STRING under the edit distance belongs to NP

The certificate gives a centre and a dynamic programming table for all pairs of suffixes of
that centre and the input strings. The verifier recomputes the minimum in each cell by scanning
for neighbours. It needs neither a prescribed order nor uniqueness: induction on the sum of
the suffix lengths forces every accepted cell to have the correct distance.

If the binary radius covers every input length, the empty centre works. Otherwise a string longer
than the radius bounds the centre length by twice the input length. The verifier compares the
radius in binary and only uses unary counters for distances inside the table.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CenterStringEditDistance

open Cslib.Algorithms.Lean
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open BitstringEncoding ComplexityTheory Computability
open ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Word := List ℕ
private abbrev Bits := List Bool
private abbrev dist (x y : Word) := (editDistance x y).ret.distance

/-! ### The recurrence at the first letters -/

private theorem recurrence (a b : ℕ) (x y : Word) :
    dist (a :: x) (b :: y) = min (dist x (b :: y) + 1)
      (min (dist (a :: x) y + 1) (dist x y + (decide (a ≠ b)).toNat)) := by
  apply le_antisymm
  · refine le_min ?_ (le_min ?_ ?_)
    · have h := editDistance_append_le [a] x [] (b :: y)
      simpa [dist, editDistance_nil_right, Nat.add_comm] using h
    · have h := editDistance_append_le [] (a :: x) [b] y
      simpa [dist, editDistance_nil_left, Nat.add_comm] using h
    · have h : dist [a] [b] ≤ (decide (a ≠ b)).toNat := by
        by_cases e : a = b
        · simp [dist, e, editDistance_self]
        · exact (editDistance_minimal [a] [b] [.substitute a b] (by
            simp [EditScript.Transforms, EditScript.apply?])).trans (by simp [e, EditScript.cost,
              EditStep.cost])
      exact (editDistance_append_le [a] x [b] y).trans (by rw [Nat.add_comm]; gcongr)
  · have hs := editDistance_script_applies (a :: x) (b :: y)
    unfold dist
    rw [← editDistance_script_cost (a :: x) (b :: y)]
    generalize (editDistance (a :: x) (b :: y)).ret.script = p at hs ⊢
    cases p with
    | nil => simp [EditScript.Transforms, EditScript.apply?] at hs
    | cons op p =>
      cases op <;> simp only [EditScript.Transforms, EditScript.apply?, beq_iff_eq,
        ite_eq_iff, Option.map_eq_some_iff, List.cons.injEq, reduceCtorEq, and_false,
        or_false] at hs
      · obtain ⟨rfl, z, hz, rfl, rfl⟩ := hs
        have := editDistance_minimal x z p hz
        simp only [EditScript.cost, EditStep.cost, ne_eq, not_true_eq_false, decide_false,
          Bool.toNat_false]
        omega
      · obtain ⟨rfl, hp⟩ := hs
        have := editDistance_minimal x (b :: y) p hp
        simp only [EditScript.cost, EditStep.cost]
        omega
      · obtain ⟨z, hz, rfl, rfl⟩ := hs
        have := editDistance_minimal (a :: x) z p hz
        simp only [EditScript.cost, EditStep.cost]
        omega
      · obtain ⟨rfl, z, hz, rfl, rfl⟩ := hs
        have := editDistance_minimal x z p hz
        simp only [EditScript.cost, EditStep.cost]
        rename_i a b
        cases decide (a ≠ b) <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

/-! ### Local checks on the distance table -/

-- A cell stores two suffixes, a binary value and a list whose length is that same value.
private abbrev Cell := Word × Word × ℕ × Bits
private abbrev Certificate := Word × List Cell

-- With `upper` set, the proposed number `d` bounds the cost of this alternative from above.
private def query (tab : List Cell) (x y : Word) (d : ℕ) (pay upper : Bool) : Bool :=
  tab.any fun c => decide (c.1 = x) && decide (c.2.1 = y) &&
    (if upper then decide (c.2.2.2.length + pay.toNat ≤ d)
     else decide (d ≤ c.2.2.2.length + pay.toNat))

-- The proposed value is at most all three costs, and at least one of them.
private def minimumOK (del ins diag : Bool → Bool) : Bool :=
  del false && ins false && diag false && (del true || ins true || diag true)

private def cellOK (tab : List Cell) (c : Cell) : Bool :=
  let x := c.1
  let y := c.2.1
  let d := c.2.2.1
  decide (c.2.2.2.length = d) &&
    (if x.isEmpty then decide (y.length = d)
     else if y.isEmpty then decide (x.length = d)
     else minimumOK (query tab x.tail y d true) (query tab x y.tail d true)
       (query tab x.tail y.tail d (decide (x.headD 0 ≠ y.headD 0))))

private theorem query_sound {tab : List Cell} {x y : Word} {d : ℕ} {pay upper : Bool}
    (h : query tab x y d pay upper)
    (ih : ∀ c ∈ tab, c.1 = x → c.2.1 = y → c.2.2.2.length = dist x y) :
    if upper then dist x y + pay.toNat ≤ d else d ≤ dist x y + pay.toNat := by
  obtain ⟨c, hc, hv⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  rw [← ih c hc hv.1.1 hv.1.2]
  split <;> rename_i he <;> simpa [he] using hv.2

private theorem table_sound {tab : List Cell} (ht : tab.all (cellOK tab))
    (x y : Word) (d : ℕ) (u : Bits) (hc : (x, y, d, u) ∈ tab) : u.length = dist x y := by
  have hv := List.all_eq_true.mp ht _ hc
  simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq] at hv
  rw [hv.1]
  cases x with
  | nil => simpa [dist, editDistance_nil_left, eq_comm] using hv.2
  | cons a x =>
    cases y with
    | nil => simpa [dist, editDistance_nil_right, eq_comm] using hv.2
    | cons b y =>
      have child (s t : Word) (hlt : s.length + t.length < (a :: x).length + (b :: y).length)
          (c : Cell) (hm : c ∈ tab) (hx : c.1 = s) (hy : c.2.1 = t) :
          c.2.2.2.length = dist s t := by
        obtain ⟨s', t', k, w⟩ := c
        change s' = s at hx
        change t' = t at hy
        subst s' t'
        exact table_sound ht s t k w hm
      have hd := child x (b :: y) (by simp)
      have hi := child (a :: x) y (by simp)
      have hm := child x y (by simp; omega)
      have h := hv.2
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
        List.headD_cons, minimumOK, Bool.and_eq_true, Bool.or_eq_true] at h
      have hl₁ := query_sound h.1.1.1 hd
      have hl₂ := query_sound h.1.1.2 hi
      have hl₃ := query_sound h.1.2 hm
      rw [recurrence]
      refine le_antisymm (le_min hl₁ (le_min hl₂ hl₃)) ?_
      rw [min_le_iff, min_le_iff]
      rcases h.2 with (h | h) | h
      · exact .inl (query_sound h hd)
      · exact .inr (.inl (query_sound h hi))
      · exact .inr (.inr (query_sound h hm))
termination_by x.length + y.length

private def entry (q : Word × Word) : Cell :=
  let d := dist q.1 q.2
  (q.1, q.2, d, List.replicate d false)

private def table (t : Word) (ss : List Word) : List Cell :=
  (t.tails.product (ss.flatMap List.tails)).map entry

private theorem query_complete {t x y : Word} {ss : List Word} (hx : x <:+ t)
    (hy : y ∈ ss.flatMap List.tails) (d : ℕ) (pay upper : Bool)
    (h : if upper then dist x y + pay.toNat ≤ d else d ≤ dist x y + pay.toNat) :
    query (table t ss) x y d pay upper := by
  refine List.any_eq_true.mpr ⟨entry (x, y), List.mem_map_of_mem
    (List.mem_product.mpr ⟨(List.mem_tails _ _).mpr hx, hy⟩), ?_⟩
  cases upper <;> simpa [entry] using h

private theorem table_complete (t : Word) (ss : List Word) :
    (table t ss).all (cellOK (table t ss)) := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := List.mem_map.mp hc
  obtain ⟨hx, hy⟩ := List.mem_product.mp hxy
  rw [List.mem_tails] at hx
  simp only [cellOK, entry, List.length_replicate, decide_true, Bool.true_and]
  cases x with
  | nil => simp [dist, editDistance_nil_left]
  | cons a x =>
    cases y with
    | nil => simp [dist, editDistance_nil_right]
    | cons b y =>
      have hx' := (List.suffix_cons a x).trans hx
      have hy' : y ∈ ss.flatMap List.tails := by
        obtain ⟨s, hs, h⟩ := List.mem_flatMap.mp hy
        exact List.mem_flatMap.mpr ⟨s, hs, (List.mem_tails _ _).mpr
          ((List.suffix_cons b y).trans ((List.mem_tails _ _).mp h))⟩
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
        List.headD_cons, minimumOK, Bool.and_eq_true, Bool.or_eq_true, recurrence a b x y]
      refine ⟨⟨⟨query_complete hx' hy _ _ _ (min_le_left _ _),
        query_complete hx hy' _ _ _ (le_trans (min_le_right _ _) (min_le_left _ _))⟩,
        query_complete hx' hy' _ _ _ (le_trans (min_le_right _ _) (min_le_right _ _))⟩, ?_⟩
      rcases le_total (dist x (b :: y) + 1)
          (min (dist (a :: x) y + 1) (dist x y + (decide (a ≠ b)).toNat)) with h | h
      · exact .inl (.inl (query_complete hx' hy _ _ _ (le_min le_rfl h)))
      · rcases le_total (dist (a :: x) y + 1) (dist x y + (decide (a ≠ b)).toNat) with e | e
        · rw [min_eq_left e] at h ⊢
          exact .inl (.inr (query_complete hx hy' _ _ _ (le_min h le_rfl)))
        · rw [min_eq_right e] at h ⊢
          exact .inr (query_complete hx' hy' _ _ _ (le_min h le_rfl))

private def check (i : CenterStringEditDistanceInstance) (c : Certificate) : Bool :=
  decide (0 < i.1) && !i.2.1.isEmpty && c.1.all (fun a => decide (a < i.1)) &&
    c.2.all (cellOK c.2) && i.2.1.all fun s =>
      s.all (fun a => decide (a < i.1)) && query c.2 c.1 s i.2.2 false true

private theorem sound {i : CenterStringEditDistanceInstance} {c : Certificate} (h : check i c) :
    WellFormed i ∧ CenterStringEditDistanceFeasible i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hn⟩, ht⟩, hc⟩, hs⟩ := h
  refine ⟨⟨ha, fun he => by simp [he] at hn, fun s h => (hs s h).1⟩, c.1, ht, ?_⟩
  intro s h
  have hu := query_sound (hs s h).2 (by
    rintro ⟨x, y, d, u⟩ hm rfl rfl
    exact table_sound (List.all_eq_true.mpr hc) _ _ d u hm)
  exact hu

private theorem complete {i : CenterStringEditDistanceInstance} (hw : WellFormed i)
    {t : Word} (ht : ∀ a ∈ t, a < i.1) (hd : ∀ s ∈ i.2.1, dist t s ≤ i.2.2) :
    check i (t, table t i.2.1) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, table_complete, and_true,
    List.all_eq_true]
  refine ⟨⟨⟨hw.1, by simp [hw.2.1]⟩, ht⟩, fun s hs => ⟨hw.2.2 s hs, ?_⟩⟩
  exact query_complete List.suffix_rfl
    (List.mem_flatMap.mpr ⟨s, hs, (List.mem_tails _ _).mpr List.suffix_rfl⟩) _ _ _ (hd s hs)

/-! ### Reading the table on arbitrary encodings -/

private def sameWord (u v : Bits) : Bool :=
  all2 (fun _ p q => decide (decodeNat p = decodeNat q)) [] u v

private theorem sameWord_eq {u v : Bits} {x y : Word} (hu : bitDecode u = some x)
    (hv : bitDecode v = some y) : sameWord u v = decide (x = y) := by
  unfold sameWord
  rw [all2_decode (Q := fun a b => decide (a = b)) hu hv (by
    intro p q a b hp hq
    rw [show decodeNat p = a from Option.some.inj hp,
      show decodeNat q = b from Option.some.inj hq])]
  rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, decide_eq_true_eq]
  have e := List.forall₂_iff_zip (R := fun a b : ℕ => a = b) (l₁ := x) (l₂ := y)
  rw [List.forall₂_eq_eq_eq] at e
  simp only [decide_eq_true_eq, Prod.forall]
  exact e.symm

-- On a successfully decoded word, splitting off a frame implements head and tail even for
-- noncanonical letters. The default head of the empty word is zero.
private theorem splitWord {u : Bits} {x : Word} (hu : bitDecode u = some x) :
    u.isEmpty = x.isEmpty ∧ decodeNat (firstFrame u) = x.headD 0 ∧
      bitDecode (afterFrame u) = some x.tail := by
  rw [decode_list_nat] at hu
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hu
  rw [blocks_decode_sound hb]
  cases bs with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons p ps =>
    simp only [List.map_cons, List.flatten_cons, firstFrame_delimit, afterFrame_delimit,
      List.headD_cons, List.tail_cons, decode_list_nat, undelimitBlocks_flatten_delimit,
      Option.map_some, and_self, and_true]
    cases p <;> rfl

-- The query context holds the two sought suffixes, the binary bound and an optional charge.
-- Prepending that charge to the cell's unary counter adds the edit cost without binary addition.
private def matchCell (upper : Bool) (q c : Bits) : Bool :=
  let d := firstFrame (afterFrame (afterFrame q))
  let cost := afterFrame (afterFrame (afterFrame q)) ++ afterFrame (afterFrame (afterFrame c))
  sameWord (firstFrame c) (firstFrame q) &&
    sameWord (firstFrame (afterFrame c)) (firstFrame (afterFrame q)) &&
    (if upper then !frameLt d cost else frameLt d cost || frameCountEq d cost)

private def rawQuery (tab x y d : Bits) (pay upper : Bool) : Bool :=
  anyF (matchCell upper) (delimit x ++ (delimit y ++ (delimit d ++
    (if pay then delimit [false] else [])))) tab

private theorem rawQuery_eq {tab x y d : Bits} {cs : List Cell} {s t : Word} {k : ℕ}
    (ht : bitDecode tab = some cs) (hx : bitDecode x = some s) (hy : bitDecode y = some t)
    (hd : decodeNat d = k) (pay upper : Bool) : rawQuery tab x y d pay upper =
      query cs s t k pay upper := by
  unfold rawQuery query
  apply anyF_decode ht
  rintro b ⟨v, w, n, u⟩ hb
  obtain ⟨hv, h₁⟩ := decode_pair_fields hb
  obtain ⟨hw, h₂⟩ := decode_pair_fields h₁
  have hu := (decode_pair_fields h₂).2
  simp only [matchCell, firstFrame_delimit, afterFrame_delimit, sameWord_eq hv hx,
    sameWord_eq hw hy]
  generalize afterFrame (afterFrame (afterFrame b)) = r at hu ⊢
  have he : bitDecode ((if pay then delimit [false] else []) ++ r) =
      some (if pay then false :: u else u) := by
    cases pay
    · exact hu
    · change bitDecode (delimit [false] ++ r) = some (false :: u)
      rw [decode_list_delimit, hu]
      rfl
  rw [frameLt_decode he, frameCountEq_decode he, hd]
  congr 1
  cases pay <;> cases upper <;> rw [Bool.eq_iff_iff] <;> simp <;> omega

private def rawCell (tab c : Bits) : Bool :=
  let x := firstFrame c
  let y := firstFrame (afterFrame c)
  let d := firstFrame (afterFrame (afterFrame c))
  let u := afterFrame (afterFrame (afterFrame c))
  frameCountEq d u &&
    (if x.isEmpty then frameCountEq d y
     else if y.isEmpty then frameCountEq d x
     else minimumOK (rawQuery tab (afterFrame x) y d true) (rawQuery tab x (afterFrame y) d true)
       (rawQuery tab (afterFrame x) (afterFrame y) d
         (!decide (decodeNat (firstFrame x) = decodeNat (firstFrame y)))))

private theorem rawCell_eq {tab c : Bits} {cs : List Cell} {v : Cell}
    (ht : bitDecode tab = some cs) (hc : bitDecode c = some v) : rawCell tab c = cellOK cs v := by
  obtain ⟨x, y, d, u⟩ := v
  obtain ⟨hx, h₁⟩ := decode_pair_fields hc
  obtain ⟨hy, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hd, hu⟩ := decode_pair_fields h₂
  have he : decodeNat (firstFrame (afterFrame (afterFrame c))) = d := Option.some.inj hd
  obtain ⟨ex, ax, tx⟩ := splitWord hx
  obtain ⟨ey, ay, ty⟩ := splitWord hy
  simp only [rawCell, cellOK, minimumOK, frameCountEq_decode hu, frameCountEq_decode hx,
    frameCountEq_decode hy, ex, ey, ax, ay, he, rawQuery_eq ht tx hy he, rawQuery_eq ht hx ty he,
    rawQuery_eq ht tx ty he, ne_eq, decide_not]

private def letters (a s : Bits) := allF (fun k p => decide (decodeNat p < decodeNat k)) a s

private def rowOK (q s : Bits) : Bool :=
  letters (firstFrame q) s && rawQuery (afterFrame (afterFrame (afterFrame q)))
    (firstFrame (afterFrame q)) s (firstFrame (afterFrame (afterFrame q))) false true

private def rawCheck (x w : Bits) : Bool :=
  let a := firstFrame x
  let ss := firstFrame (afterFrame x)
  let k := afterFrame (afterFrame x)
  let t := firstFrame w
  let tab := afterFrame w
  !a.isEmpty && !frameCountEq [] ss && letters a t && allF rawCell tab tab &&
    allF rowOK (delimit a ++ (delimit t ++ (delimit k ++ tab))) ss

private theorem letters_eq {a s : Bits} {n : ℕ} {v : Word} (ha : decodeNat a = n)
    (hs : bitDecode s = some v) : letters a s = v.all (fun i => decide (i < n)) := by
  apply allF_decode hs
  intro b i hb
  rw [ha, show decodeNat b = i from Option.some.inj hb]

private theorem rawCheck_eq {x w : Bits} {i : CenterStringEditDistanceInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : rawCheck x w = check i c := by
  obtain ⟨a, ss, k⟩ := i
  obtain ⟨t, tab⟩ := c
  obtain ⟨ha, hr⟩ := decode_pair_fields hx
  obtain ⟨hs, hk⟩ := decode_pair_fields hr
  obtain ⟨ht, hb⟩ := decode_pair_fields hw
  have ea : decodeNat (firstFrame x) = a := Option.some.inj ha
  have ek : decodeNat (afterFrame (afterFrame x)) = k := Option.some.inj hk
  have hpos : (!(firstFrame x).isEmpty) = decide (0 < a) := by
    rw [Bool.eq_iff_iff, ← ea, decide_eq_true_eq, Nat.pos_iff_ne_zero]
    simp [decodeNat_eq_zero_iff]
  have hne : frameCountEq [] (firstFrame (afterFrame x)) = ss.isEmpty := by
    rw [frameCountEq_decode hs, show decodeNat [] = 0 from rfl, Bool.eq_iff_iff]
    simp
  have hall : allF rawCell (afterFrame w) (afterFrame w) = tab.all (cellOK tab) :=
    allF_decode hb fun _ _ h => rawCell_eq hb h
  simp only [rawCheck, check, hpos, hne, letters_eq ea ht, hall]
  congr 1
  apply allF_decode hs
  intro b s h
  simp only [rowOK, firstFrame_delimit, afterFrame_delimit, letters_eq ea h,
    rawQuery_eq hb ht h ek]

private def verify (p : Bits × Bits) : Bool :=
  (bitDecode (α := CenterStringEditDistanceInstance) p.1).isSome &&
    (bitDecode (α := Certificate) p.2).isSome && rawCheck p.1 p.2

/-! ### Polynomial time on bit strings -/

private theorem polySameWord {u v : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => sameWord (u s) (v s) := by
  unfold sameWord
  exact polyAll2 (P := fun _ p q => decide (decodeNat p = decodeNat q))
    (polyNatEq (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame))
    (polyConst []) hu hv

private theorem polyMatchCell (upper : Bool) :
    IsPolyTime fun s => matchCell upper (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have q₂ := (f.comp r).comp r
  have c₂ := (r.comp r).comp r
  have d := q₂.comp f
  have cost := polyAppend (q₂.comp r) (c₂.comp r)
  have hm := combine Bool.and (polySameWord (r.comp f) (f.comp f))
    (polySameWord ((r.comp r).comp f) ((f.comp r).comp f))
  cases upper
  · exact combine Bool.and hm (combine Bool.or (polyFrameLt d cost) (polyFrameCountEq d cost))
  · exact combine Bool.and hm (polyNotB (polyFrameLt d cost))

private theorem polyQuery {tab x y d : Bits → Bits} {pay : Bits → Bool} (ht : IsPolyTime tab)
    (hx : IsPolyTime x) (hy : IsPolyTime y) (hd : IsPolyTime d) (hp : IsPolyTime pay)
    (upper : Bool) : IsPolyTime fun s => rawQuery (tab s) (x s) (y s) (d s) (pay s) upper :=
  polyAnyF (P := matchCell upper) (polyMatchCell upper) (polyPack hx (polyPack hy
    (polyPack hd (polyIte hp (polyConst (delimit [false])) (polyConst []))))) ht

private theorem polyMinimum {a b c : Bits → Bool → Bool}
    (ha : ∀ u, IsPolyTime fun s => a s u) (hb : ∀ u, IsPolyTime fun s => b s u)
    (hc : ∀ u, IsPolyTime fun s => c s u) : IsPolyTime fun s => minimumOK (a s) (b s) (c s) :=
  combine Bool.and (combine Bool.and (combine Bool.and (ha false) (hb false)) (hc false))
    (combine Bool.or (combine Bool.or (ha true) (hb true)) (hc true))

private theorem polyCell : IsPolyTime fun s => rawCell (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have x := r.comp f
  have y := (r.comp r).comp f
  have d := ((r.comp r).comp r).comp f
  have u := ((r.comp r).comp r).comp r
  have pay := polyNotB (polyNatEq (x.comp f) (y.comp f))
  have one : IsPolyTime (fun _ : Bits => true) := polyHead (polyConst [true])
  have m := polyMinimum (polyQuery f (x.comp r) y d one) (polyQuery f x (y.comp r) d one)
    (polyQuery f (x.comp r) (y.comp r) d pay)
  exact combine Bool.and (polyFrameCountEq d u) (polyIteB (x.comp polyIsEmpty)
    (polyFrameCountEq d y) (polyIteB (y.comp polyIsEmpty) (polyFrameCountEq d x) m))

private theorem polyLetters {a s : Bits → Bits} (ha : IsPolyTime a) (hs : IsPolyTime s) :
    IsPolyTime fun b => letters (a b) (s b) :=
  polyAllF (P := fun k p => decide (decodeNat p < decodeNat k))
    (polyNatLt polyAfterFrame polyFirstFrame) ha hs

private theorem polyRow : IsPolyTime fun s => rowOK (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have z := (f.comp r).comp r
  have zero : IsPolyTime (fun _ : Bits => false) := polyHead (polyConst [])
  exact combine Bool.and (polyLetters (f.comp f) r)
    (polyQuery (z.comp r) ((f.comp r).comp f) r (z.comp f) zero true)

private theorem polyRaw {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => rawCheck (x s) (w s) := by
  have a := hx.comp polyFirstFrame
  have ss := (hx.comp polyAfterFrame).comp polyFirstFrame
  have k := (hx.comp polyAfterFrame).comp polyAfterFrame
  have t := hw.comp polyFirstFrame
  have tab := hw.comp polyAfterFrame
  have hn := combine Bool.and (polyNotB (a.comp polyIsEmpty))
    (polyNotB (polyFrameCountEq (polyConst []) ss))
  have hc := combine Bool.and (combine Bool.and hn (polyLetters a t))
    (polyAllF (P := rawCell) polyCell tab tab)
  exact combine Bool.and hc (polyAllF (P := rowOK) polyRow
    (polyPack a (polyPack t (polyPack k tab))) ss)

private theorem polyVerify : IsPolyTime verify := by
  have word := polyDecodable_list polyDecodable_nat
  have cells := polyDecodable_list (polyDecodable_prod word (polyDecodable_prod word
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list polyDecodable_bool))))
  have inst := polyDecodable_prod polyDecodable_nat (polyDecodable_prod
    (polyDecodable_list word) polyDecodable_nat)
  have bits : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp bits
  have w := polyAfterFrame.comp bits
  apply polyFromRaw (combine Bool.and (combine Bool.and (inst _ x)
    (polyDecodable_prod word cells _ w)) (polyRaw x w))
  rintro ⟨a, b⟩
  rw [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### Bounding the certificate by the raw input length -/

private theorem shortCentre {i : CenterStringEditDistanceInstance}
    (hf : CenterStringEditDistanceFeasible i) {n : ℕ} (hs : ∀ s ∈ i.2.1, s.length ≤ n) :
    ∃ t : Word, t.length ≤ 2 * n ∧ (∀ a ∈ t, a < i.1) ∧ ∀ s ∈ i.2.1, dist t s ≤ i.2.2 := by
  by_cases h : ∀ s ∈ i.2.1, s.length ≤ i.2.2
  · exact ⟨[], by simp, by simp, fun s hm => by simpa [dist, editDistance_nil_left] using h s hm⟩
  push Not at h
  obtain ⟨s, hm, hk⟩ := h
  obtain ⟨t, ht, hd⟩ := hf
  have hlen := length_le_length_add_editDistance s t
  rw [editDistance_comm] at hlen
  have := hd s hm
  have := hs s hm
  exact ⟨t, by omega, ht, hd⟩

-- The bit budget of either word of a cell, and of the whole framed cell.
private def wordBudget (n : ℕ) := 2 * n * (2 * (n + 1) + 1)
private def frameBudget (n : ℕ) := 2 * (4 * wordBudget n + 15 * n + 3) + 1

private theorem entry_bound {n a : ℕ} (ha : a.size ≤ n + 1) {x y : Word}
    (hx : x.length ≤ 2 * n) (hy : y.length ≤ n) (lx : ∀ i ∈ x, i < a)
    (ly : ∀ i ∈ y, i < a) : (delimit (bitEncode (entry (x, y)))).length ≤ frameBudget n := by
  have word (s : Word) (h : s.length ≤ 2 * n) (l : ∀ i ∈ s, i < a) :
      (bitEncode s).length ≤ wordBudget n :=
    (list_nat_encode_length_le s (n + 1) fun i hi =>
      (Nat.size_le_size (l i hi).le).trans ha).trans (Nat.mul_le_mul_right _ h)
  have bx := word x hx lx
  have by' := word y (by omega) ly
  have hd : dist x y ≤ x.length + y.length := editDistance_le_length_add_length x y
  have sz : (dist x y).size ≤ dist x y := Nat.size_le.mpr Nat.lt_two_pow_self
  change (delimit (delimit (bitEncode x) ++ (delimit (bitEncode y) ++
    (delimit (bitEncode (dist x y)) ++ bitEncode (List.replicate (dist x y) false))))).length ≤ _
  simp only [frameBudget, length_delimit, List.length_append, BinaryNatEncoding.length_bitEncode,
    length_bitEncode_bits, List.length_replicate]
  omega

private theorem table_bound {n a : ℕ} {t : Word} {ss : List Word} (ha : a.size ≤ n + 1)
    (ht : t.length ≤ 2 * n) (lt : ∀ i ∈ t, i < a) (hss : ss.length ≤ n)
    (hs : ∀ s ∈ ss, s.length ≤ n) (ls : ∀ s ∈ ss, ∀ i ∈ s, i < a) :
    (bitEncode (table t ss)).length ≤ (2 * n + 1) * (n * (n + 1)) * frameBudget n := by
  have cols : (ss.flatMap List.tails).length ≤ n * (n + 1) := by
    rw [List.length_flatMap]
    refine (List.sum_le_length_nsmul _ (n + 1) ?_).trans ?_
    · intro m hm
      obtain ⟨s, h, rfl⟩ := List.mem_map.mp hm
      simpa [List.length_tails] using hs s h
    · rw [List.length_map, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hss
  let cells := t.tails.product (ss.flatMap List.tails)
  change (((cells.map entry).map bitEncode).map delimit).flatten.length ≤ _
  rw [List.map_map, List.length_flatten]
  refine (List.sum_le_length_nsmul _ (frameBudget n) ?_).trans ?_
  · intro m hm
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hx, hy⟩ := List.mem_product.mp hxy
    obtain ⟨s, h, hy⟩ := List.mem_flatMap.mp hy
    rw [List.mem_tails] at hx hy
    exact entry_bound ha (hx.length_le.trans ht) (hy.length_le.trans (hs s h))
      (fun i hi => lt i (hx.subset hi)) (fun i hi => ls s h i (hy.subset hi))
  · have count : cells.length = t.tails.length * (ss.flatMap List.tails).length :=
      List.length_product _ _
    simp only [List.length_map, count, List.length_tails, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.succ_le_succ ht) cols)

open Polynomial in
private noncomputable def budget : Polynomial ℕ :=
  let w := C 2 * X * (C 2 * (X + 1) + 1)
  let f := C 2 * (C 4 * w + C 15 * X + C 3) + 1
  C 2 * w + 1 + (C 2 * X + 1) * (X * (X + 1)) * f

private theorem shortCertificate {x : Bits} {i : CenterStringEditDistanceInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : CenterStringEditDistanceFeasible i) :
    ∃ c : Certificate, (bitEncode c).length ≤ budget.eval x.length ∧ check i c := by
  obtain ⟨a, ss, k⟩ := i
  have hss := decoded_middle_list_length_le hx
  obtain ⟨p, r, he, hp, hr⟩ := decoded_pair_parts hx
  obtain ⟨q, z, er, hq, _⟩ := decoded_pair_parts hr
  have hl := congrArg List.length he
  rw [er, List.length_append, length_delimit, List.length_append, length_delimit] at hl
  have ha : a.size ≤ x.length + 1 := by
    have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, show decodeNat p = a from Option.some.inj hp] at h
    omega
  have hs : ∀ s ∈ ss, s.length ≤ x.length := by
    intro s hm
    have h₁ := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hq
    have h₂ : s.length ≤ (ss.map List.length).sum := List.le_sum_of_mem (List.mem_map_of_mem hm)
    omega
  obtain ⟨t, ht, lt, hd⟩ := shortCentre hf hs
  have htab := table_bound ha ht lt hss hs hw.2.2
  have hword : (bitEncode t).length ≤ wordBudget x.length :=
    (list_nat_encode_length_le t (x.length + 1) fun i h =>
      (Nat.size_le_size (lt i h).le).trans ha).trans (Nat.mul_le_mul_right _ ht)
  refine ⟨(t, table t ss), ?_, complete hw lt hd⟩
  change (delimit (bitEncode t) ++ bitEncode (table t ss)).length ≤ _
  rw [List.length_append, length_delimit]
  simpa [budget, frameBudget, wordBudget] using
    Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hword) 1) htab

/-- **CENTER STRING under the edit distance belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem centerStringEditDistance_mem_NP :
    centerStringEditDistanceDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨budget, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := CenterStringEditDistanceInstance) x with
  | none => simp [centerStringEditDistanceDec, hx, verify]
  | some i =>
    simp only [centerStringEditDistanceDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hl, hc⟩ := shortCertificate hx hw hf
      exact ⟨bitEncode c, hl, by simp [verify, hx, bitDecode_bitEncode,
        rawCheck_eq hx (bitDecode_bitEncode c), hc]⟩
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c => exact sound (c := c) (by simpa [verify, hx, hw, rawCheck_eq hx hw] using hv)

end MetaMathlibExt.Complexity.NPComplete.CenterStringEditDistance
