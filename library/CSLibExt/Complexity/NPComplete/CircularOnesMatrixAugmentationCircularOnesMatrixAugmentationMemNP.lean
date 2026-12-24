/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import Mathlib.Data.Fintype.Prod
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

public import CSLibExt.Complexity.NPComplete.CircularOnesSubmatrixMemNP
public import CSLibExt.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentationDefs
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-!
# CIRCULAR ONES MATRIX AUGMENTATION belongs to NP

The theorem `circularOnesMatrixAugmentation_mem_NP` proves membership in NP with a certificate
of ranked columns, row indices and changed cells. Its framed-list verifier checks the matrix
shape, the change budget and consecutive ones or consecutive zeros in each row.

The certificate has a cubic size bound in the encoded input length. With no rows, a constant
certificate avoids any bound on the number of columns.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CircularOnesMatrixAugmentation

open MetaMathlibExt.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentation

/-- A matrix `B` with rows `Fin m` and columns `Fin n` has the circular ones property: some
permutation `σ` of the columns makes, in every row of the permuted matrix, the `1`'s
consecutive or the `0`'s consecutive. -/
def HasCircularOnes {m n : ℕ} (B : Fin m → Fin n → Bool) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ r : Fin m,
    CircularOnesSubmatrix.EntriesConsecutive (List.ofFn (B r)) σ true ∨
      CircularOnesSubmatrix.EntriesConsecutive (List.ofFn (B r)) σ false

/-- Some matrix `A'` (`B`) that agrees with `A` except at `K` or fewer entries where `A` has a
`0` and `A'` has a `1` has the circular ones property. -/
def CircularOnesMatrixAugmentationFeasible
    (i : ConsecutiveOnesMatrixAugmentationInstance) : Prop :=
  ∃ B : Fin i.2.1.length → Fin i.1 → Bool,
    (∀ r c, entry i r c = true → B r c = true) ∧
      (Finset.univ.filter fun p : Fin i.2.1.length × Fin i.1 =>
        entry i p.1 p.2 = false ∧ B p.1 p.2 = true).card ≤ i.2.2 ∧
      HasCircularOnes B

open Classical in
/-- CIRCULAR ONES MATRIX AUGMENTATION as a decision problem over bitstrings. -/
noncomputable def circularOnesMatrixAugmentationDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ConsecutiveOnesMatrixAugmentationInstance) x with
  | some i => decide (ConsecutiveOnesMatrixAugmentation.WellFormed i ∧
      CircularOnesMatrixAugmentationFeasible i)
  | none => false

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTree
  (ascending ascending_iff mem_of_pairwise length_encode_list_le decode_shift pairEqRaw
    pairEqRaw_eq)

private abbrev Certificate := ℕ × List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)

private def augmented (i : ConsecutiveOnesMatrixAugmentationInstance) (d : List (ℕ × ℕ))
    (r c : ℕ) : Bool :=
  (i.2.1.getD r []).getD c false || decide ((r, c) ∈ d)

private def interval (i : ConsecutiveOnesMatrixAugmentationInstance) (d : List (ℕ × ℕ)) (u : List
    (ℕ × ℕ)) (r : ℕ) (b : Bool) : Bool :=
  u.all fun p => u.all fun q => u.all fun t =>
    decide (q.1 < p.1) || decide (t.1 < q.1) || !(augmented i d r p.2 == b) ||
      !(augmented i d r t.2 == b) || (augmented i d r q.2 == b)

private theorem interval_iff {i : ConsecutiveOnesMatrixAugmentationInstance} {d : List (ℕ × ℕ)}
    {u : List (ℕ × ℕ)} {r : ℕ} {b : Bool} :
    interval i d u r b = true ↔
      ∀ p ∈ u, ∀ q ∈ u, ∀ t ∈ u, p.1 ≤ q.1 → q.1 ≤ t.1 →
        augmented i d r p.2 = b → augmented i d r t.2 = b → augmented i d r q.2 = b := by
  simp [interval, imp_iff_not_or, or_assoc]

private def abstractCheck (i : ConsecutiveOnesMatrixAugmentationInstance)
    (v : Certificate) : Bool :=
  (i.2.1.all (fun a => decide (a.length = i.1)) && decide (0 < i.2.2)) &&
    (decide (i.2.1.length = 0) ||
      (decide (v.1 = i.2.1.length) && decide (v.2.1.length = v.1) &&
        (decide (v.2.1 = []) || ascending id v.2.1 v.1) &&
        decide (v.2.2.1.length = i.1) &&
        (decide (v.2.2.1 = []) || ascending Prod.fst v.2.2.1 (i.1, 0)) &&
        v.2.2.1.all (fun p => decide (p.2 < i.1) && v.2.2.1.all fun q =>
          !decide (p.2 = q.2) || decide (p.1 = q.1)) &&
        decide (v.2.2.2.length ≤ i.2.2) &&
        v.2.1.all fun r => interval i v.2.2.2 v.2.2.1 r true ||
          interval i v.2.2.2 v.2.2.1 r false))

private theorem sorted_facts {α : Type} {l : List α} {s : α} {key : α → ℕ}
    (h : l = [] ∨ ascending key l s = true) :
    (l.map key).Pairwise (· < ·) ∧ ∀ p ∈ l, key p < key s := by
  rcases h with rfl | h
  · simp
  · exact (ascending_iff.mp h).2

private theorem augmented_entry (i : ConsecutiveOnesMatrixAugmentationInstance) (d : List (ℕ × ℕ))
    (r : Fin i.2.1.length) (c : Fin i.1) :
    augmented i d r c = (entry i r c || decide ((r.val, c.val) ∈ d)) := by
  simp only [augmented, entry, List.getD_eq_getElem _ _ r.isLt, List.get_eq_getElem]

private theorem abstract_sound {i : ConsecutiveOnesMatrixAugmentationInstance} {v : Certificate}
    (h : abstractCheck i v = true) : WellFormed i ∧ CircularOnesMatrixAugmentationFeasible i := by
  classical
  obtain ⟨n, rows, k⟩ := i
  obtain ⟨m, rs, u, d⟩ := v
  simp only [abstractCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨hw, hz | h⟩ := h
  · refine ⟨hw, entry (n, rows, k), fun _ _ => id, by simp, Equiv.refl _, fun r => ?_⟩
    have hr : r.val < rows.length := r.isLt
    omega
  obtain ⟨⟨⟨⟨⟨⟨⟨hm, hrlen⟩, hr⟩, hulen⟩, hu⟩, hc⟩, hd⟩, hi⟩ := h
  subst m
  subst n
  obtain ⟨hrpair, hrbound⟩ := sorted_facts hr
  obtain ⟨hupair, _⟩ := sorted_facts hu
  have hmono : StrictMono (fun j : Fin u.length => (u.get j).1) :=
    List.pairwise_iff_get.mp (List.pairwise_map.mp hupair)
  let f : Fin u.length → Fin u.length := fun j => ⟨(u.get j).2, (hc _ (u.get_mem j)).1⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply hmono.injective
    exact ((hc _ (u.get_mem a)).2 _ (u.get_mem b)).resolve_left
      (not_not.mpr (congrArg Fin.val hab))
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  let B : Fin rows.length → Fin u.length → Bool := fun r c => augmented (u.length, rows, k) d r c
  refine ⟨hw, B, ?_, ?_, σ, ?_⟩
  · intro r c he
    simp [B, augmented_entry, he]
  · apply le_trans _ ((List.toFinset_card_le d).trans hd)
    apply Finset.card_le_card_of_injOn (fun p => (p.1.val, p.2.val))
    · intro p hp
      obtain ⟨_, hzero, hone⟩ := Finset.mem_filter.mp hp
      simpa [B, augmented_entry, hzero] using hone
    · intro p _ q _ he
      exact Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))
  · intro r
    have hmem : r.val ∈ rs := mem_of_pairwise (by simpa using hrpair) hrbound hrlen r.isLt
    have transfer {b : Bool} (hb : interval (u.length, rows, k) d u r b = true) :
        CircularOnesSubmatrix.EntriesConsecutive (List.ofFn (B r)) σ b := by
      intro a e t hae het ha ht
      have h := interval_iff.mp hb _ (u.get_mem a) _ (u.get_mem e) _ (u.get_mem t)
        (hmono.monotone hae) (hmono.monotone het)
      have lookup (j : Fin u.length) :
          (List.ofFn (B r)).getD (σ j) false = B r (σ j) := by
        rw [List.getD_eq_getElem _ _ (by simp)]
        simp
      simp only [lookup] at ha ht ⊢
      exact h ha ht
    exact (hi r hmem).imp transfer transfer

-- Each record carries its rank and column, so comparing records never iterates over a
-- binary integer. The row indices likewise come from a bounded certificate list.
private def ordered (key : List Bool → List Bool) (s xs : List Bool) : Bool :=
  frameCountEq [] xs ||
    all2 (fun _ a b => decide (decodeNat (key a) < decodeNat (key b))) [] xs
      (afterFrame xs ++ delimit s)

private theorem ordered_decode {α : Type} [BitstringEncoding α] {key : List Bool → List Bool}
    {k : α → ℕ} {s xs : List Bool} {a : α} {l : List α}
    (hx : bitDecode xs = some l) (hs : bitDecode s = some a)
    (hk : ∀ p v, bitDecode p = some v → decodeNat (key p) = k v) :
    ordered key s xs = (decide (l = []) || ascending k l a) := by
  rw [ordered, frameCountEq_decode hx,
    all2_decode (Q := fun v w => decide (k v < k w)) hx (decode_shift hx hs)
      (fun p q v w hp hq => by rw [hk p v hp, hk q w hq])]
  simp only [show decodeNat [] = 0 from rfl, List.length_eq_zero_iff, ascending]

private def tripleCheck (b : Bool) (s t : List Bool) : Bool :=
  let q := firstFrame s
  let p := firstFrame (afterFrame s)
  let row := afterFrame (afterFrame s)
  let cell := fun v =>
    (frameAt (afterFrame v) (firstFrame row)).headD false ||
      anyF pairEqRaw (delimit (firstFrame (afterFrame row)) ++ afterFrame v)
        (afterFrame (afterFrame row))
  decide (decodeNat (firstFrame q) < decodeNat (firstFrame p)) ||
    decide (decodeNat (firstFrame t) < decodeNat (firstFrame q)) ||
    !(cell p == b) || !(cell t == b) || (cell q == b)

private def loopMiddle (b : Bool) (s q : List Bool) : Bool :=
  allF (tripleCheck b) (delimit q ++ afterFrame s) (firstFrame s)

private def loopOuter (b : Bool) (s p : List Bool) : Bool :=
  allF (loopMiddle b) (delimit (firstFrame s) ++ (delimit p ++ afterFrame s)) (firstFrame s)

private def rowLoop (s r : List Bool) : Bool :=
  let a := firstFrame s
  let u := firstFrame (afterFrame s)
  let d := afterFrame (afterFrame s)
  let row := delimit (frameAt r a) ++ (delimit r ++ d)
  allF (loopOuter true) (delimit u ++ row) u ||
    allF (loopOuter false) (delimit u ++ row) u

private def checkFields (n a k m rs u d : List Bool) : Bool :=
  (allF frameCountEq n a && decide (decodeNat [] < decodeNat k)) &&
    (frameCountEq [] a ||
      (frameCountEq m a && frameCountEq m rs && ordered id m rs &&
        frameCountEq n u && ordered firstFrame (delimit n ++ []) u &&
        allF (fun s p =>
          decide (decodeNat (afterFrame p) < decodeNat (firstFrame s)) &&
            allF (fun p q => !decide (decodeNat (afterFrame p) = decodeNat (afterFrame q)) ||
              decide (decodeNat (firstFrame p) = decodeNat (firstFrame q))) p (afterFrame s))
          (delimit n ++ u) u && !frameLt k d &&
        allF rowLoop (delimit a ++ (delimit u ++ d)) rs))

private def rawCheck (x w : List Bool) : Bool :=
  checkFields (firstFrame x) (firstFrame (afterFrame x)) (afterFrame (afterFrame x))
    (firstFrame w) (firstFrame (afterFrame w)) (firstFrame (afterFrame (afterFrame w)))
    (afterFrame (afterFrame (afterFrame w)))

private def verifier (z : List Bool × List Bool) : Bool :=
  match bitDecode (α := ConsecutiveOnesMatrixAugmentationInstance) z.1 with
  | none => false
  | some _ =>
    match bitDecode (α := Certificate) z.2 with
    | none => false
    | some _ => rawCheck z.1 z.2

private theorem head_frame {a c : List Bool} {row : List Bool}
    (ha : bitDecode a = some row) :
    (frameAt c a).headD false = row.getD (decodeNat c) false := by
  by_cases hc : decodeNat c < row.length
  · rw [bool_eq_of_decode (frameAt_decode ha hc), List.headD_cons,
      List.getD_eq_getElem _ _ hc]
  · obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp ha
    have he := length_eq_of_mapM_eq_some _ hm
    simp only [frameAt, hb]
    rw [List.getD_eq_default bs _ (by omega), List.headD_nil,
      List.getD_eq_default row _ (by omega)]

private theorem readCell_decode {row : List Bool} {d : List (ℕ × ℕ)} {p : ℕ × ℕ}
    {a rb rd pp : List Bool} (ha : bitDecode a = some row) (hd : bitDecode rd = some d)
    (hp : bitDecode pp = some p) :
    ((frameAt (afterFrame pp) a).headD false ||
      anyF pairEqRaw (delimit rb ++ afterFrame pp) rd) =
      (row.getD p.2 false || decide ((decodeNat rb, p.2) ∈ d)) := by
  have hpc := (decode_pair_fields hp).2
  have he : bitDecode (α := ℕ × ℕ) (delimit rb ++ afterFrame pp) =
      some (decodeNat rb, p.2) := by
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    simp only [Option.bind_some, hpc, Option.map_some]
    rfl
  rw [head_frame ha, Option.some.inj hpc]
  congr 1
  rw [anyF_decode hd (fun q v hq => pairEqRaw_eq he hq)]
  apply Bool.eq_iff_iff.mpr
  simp

private theorem row_frame {a rb : List Bool} {rows : List (List Bool)}
    (ha : bitDecode a = some rows) :
    bitDecode (frameAt rb a) = some (rows.getD (decodeNat rb) []) := by
  by_cases hr : decodeNat rb < rows.length
  · simpa only [List.getD_eq_getElem _ _ hr] using frameAt_decode ha hr
  · obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp ha
    have he := length_eq_of_mapM_eq_some _ hm
    simp only [frameAt, hb]
    rw [List.getD_eq_default bs _ (by omega), List.getD_eq_default rows _ (by omega)]
    rfl

private theorem rowLoop_decode {i : ConsecutiveOnesMatrixAugmentationInstance} {u : List (ℕ × ℕ)}
    {d : List (ℕ × ℕ)}
    {a ub rd rb : List Bool} (ha : bitDecode a = some i.2.1)
    (hu : bitDecode ub = some u) (hd : bitDecode rd = some d) :
    rowLoop (delimit a ++ (delimit ub ++ rd)) rb =
      (interval i d u (decodeNat rb) true || interval i d u (decodeNat rb) false) := by
  have hrow := row_frame (rb := rb) ha
  have hb (b : Bool) :
      allF (loopOuter b)
        (delimit ub ++ (delimit (frameAt rb a) ++ (delimit rb ++ rd))) ub =
        interval i d u (decodeNat rb) b := by
    rw [interval]
    refine allF_decode hu fun pp p hp => ?_
    simp only [loopOuter, firstFrame_delimit, afterFrame_delimit]
    refine allF_decode hu fun qq q hq => ?_
    simp only [loopMiddle, firstFrame_delimit, afterFrame_delimit]
    refine allF_decode hu fun tt t ht => ?_
    simp only [tripleCheck, firstFrame_delimit, afterFrame_delimit,
      Option.some.inj (decode_pair_fields hp).1, Option.some.inj (decode_pair_fields hq).1,
      Option.some.inj (decode_pair_fields ht).1, readCell_decode hrow hd hp,
      readCell_decode hrow hd hq, readCell_decode hrow hd ht, augmented]
  simp only [rowLoop, firstFrame_delimit, afterFrame_delimit, hb]

private theorem rawCheck_decode {i : ConsecutiveOnesMatrixAugmentationInstance} {v : Certificate}
    {x w : List Bool}
    (hx : bitDecode x = some i) (hw : bitDecode w = some v) :
    rawCheck x w = abstractCheck i v := by
  obtain ⟨n, rows, k⟩ := i
  obtain ⟨m, rs, u, d⟩ := v
  obtain ⟨hn, hrest⟩ := decode_pair_fields hx
  obtain ⟨ha, hk⟩ := decode_pair_fields hrest
  obtain ⟨hm, htail⟩ := decode_pair_fields hw
  obtain ⟨hrs, hlast⟩ := decode_pair_fields htail
  obtain ⟨hu, hd⟩ := decode_pair_fields hlast
  have hwidth : allF frameCountEq (firstFrame x) (firstFrame (afterFrame x)) =
      rows.all (fun a => decide (a.length = n)) :=
    allF_decode ha fun a row h => by rw [frameCountEq_decode h, Option.some.inj hn]
  have hs : bitDecode (α := ℕ × ℕ) (delimit (firstFrame x) ++ []) = some (n, 0) := by
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    simp only [Option.bind_some, hn]
    rfl
  have hcol : allF (fun s p =>
      decide (decodeNat (afterFrame p) < decodeNat (firstFrame s)) &&
        allF (fun p q => !decide (decodeNat (afterFrame p) = decodeNat (afterFrame q)) ||
          decide (decodeNat (firstFrame p) = decodeNat (firstFrame q))) p (afterFrame s))
      (delimit (firstFrame x) ++ firstFrame (afterFrame (afterFrame w)))
      (firstFrame (afterFrame (afterFrame w))) =
      u.all (fun p => decide (p.2 < n) && u.all fun q =>
        !decide (p.2 = q.2) || decide (p.1 = q.1)) := by
    refine allF_decode hu fun pp p hp => ?_
    simp only [firstFrame_delimit, afterFrame_delimit, Option.some.inj hn,
      Option.some.inj (decode_pair_fields hp).2]
    congr 1
    refine allF_decode hu fun qq q hq => ?_
    simp only [Option.some.inj (decode_pair_fields hp).1,
      Option.some.inj (decode_pair_fields hp).2, Option.some.inj (decode_pair_fields hq).1,
      Option.some.inj (decode_pair_fields hq).2]
  have hrows : allF rowLoop
      (delimit (firstFrame (afterFrame x)) ++
        (delimit (firstFrame (afterFrame (afterFrame w))) ++
          afterFrame (afterFrame (afterFrame w)))) (firstFrame (afterFrame w)) =
      rs.all (fun r => interval (n, rows, k) d u r true || interval (n, rows, k) d u r false) := by
    refine allF_decode hrs fun rb r h => ?_
    simpa only [Option.some.inj h] using rowLoop_decode (i := (n, rows, k)) (rb := rb) ha hu hd
  have hro := ordered_decode (key := id) (k := id) hrs hm (fun p v h => Option.some.inj h)
  have huo := ordered_decode hu hs (fun p v h => Option.some.inj (decode_pair_fields h).1)
  apply Bool.eq_iff_iff.mpr
  simp only [rawCheck, checkFields, abstractCheck, hwidth, hcol, hrows, hro, huo,
    frameCountEq_decode ha,
    frameCountEq_decode hrs, frameCountEq_decode hu, frameLt_decode hd,
    Option.some.inj hn, Option.some.inj hk, Option.some.inj hm,
    show decodeNat [] = 0 from rfl, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_lt]
  simp only [eq_comm]

private theorem polyOrdered {key : List Bool → List Bool} (hk : IsPolyTime key)
    {s xs : List Bool → List Bool} (hs : IsPolyTime s) (hxs : IsPolyTime xs) :
    IsPolyTime fun z => ordered key (s z) (xs z) := by
  have hp := (polyAfterFrame.comp polyFirstFrame).comp hk
  have hq := (polyAfterFrame.comp polyAfterFrame).comp hk
  exact combine Bool.or (polyFrameCountEq (polyConst []) hxs)
    (polyAll2 (polyNatLt hp hq) (polyConst []) hxs
      (polyAppend (hxs.comp polyAfterFrame) (hs.comp polyDelimit)))

private theorem polyReadCell {s p : List Bool → List Bool} (hs : IsPolyTime s) (hp : IsPolyTime p) :
    IsPolyTime fun z =>
      (frameAt (afterFrame (p z)) (firstFrame (s z))).headD false ||
        anyF pairEqRaw (delimit (firstFrame (afterFrame (s z))) ++ afterFrame (p z))
          (afterFrame (afterFrame (s z))) := by
  have hc := hp.comp polyAfterFrame
  have he : IsPolyTime fun z => pairEqRaw (firstFrame z) (afterFrame z) :=
    combine Bool.and
      (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
      (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))
  exact combine Bool.or (polyHead (polyFrameAt hc (hs.comp polyFirstFrame)))
    (polyAnyF he (polyPack ((hs.comp polyAfterFrame).comp polyFirstFrame) hc)
      ((hs.comp polyAfterFrame).comp polyAfterFrame))

private theorem polyLoopOuter (b : Bool) :
    IsPolyTime fun z => loopOuter b (firstFrame z) (afterFrame z) := by
  have F := polyFirstFrame
  have T := polyAfterFrame
  have q := F.comp F
  have p := (F.comp T).comp F
  have row := (F.comp T).comp T
  have eqb {g : List Bool → Bool} (hg : IsPolyTime g) :
      IsPolyTime fun z => g z == b := combine (fun a _ => a == b) hg hg
  have ht : IsPolyTime fun z => tripleCheck b (firstFrame z) (afterFrame z) :=
    combine Bool.or (combine Bool.or (combine Bool.or (combine Bool.or
      (polyNatLt (q.comp F) (p.comp F)) (polyNatLt (T.comp F) (q.comp F)))
      (polyNotB (eqb (polyReadCell row p)))) (polyNotB (eqb (polyReadCell row T))))
      (eqb (polyReadCell row q))
  have hm : IsPolyTime fun z => loopMiddle b (firstFrame z) (afterFrame z) :=
    polyAllF ht (polyPack T (F.comp T)) (F.comp F)
  exact polyAllF hm (polyPack (F.comp F) (polyPack T (F.comp T))) (F.comp F)

private theorem polyRowLoop :
    IsPolyTime fun z => rowLoop (firstFrame z) (afterFrame z) := by
  have F := polyFirstFrame
  have T := polyAfterFrame
  have a := F.comp F
  have u := (F.comp T).comp F
  have d := (F.comp T).comp T
  have ctx := polyPack u (polyPack (polyFrameAt T a) (polyPack T d))
  exact combine Bool.or (polyAllF (polyLoopOuter true) ctx u)
    (polyAllF (polyLoopOuter false) ctx u)

private theorem polyColumnValid :
    IsPolyTime fun z => (fun s p =>
      decide (decodeNat (afterFrame p) < decodeNat (firstFrame s)) &&
        allF (fun p q => !decide (decodeNat (afterFrame p) = decodeNat (afterFrame q)) ||
          decide (decodeNat (firstFrame p) = decodeNat (firstFrame q))) p (afterFrame s))
        (firstFrame z) (afterFrame z) := by
  have F := polyFirstFrame
  have T := polyAfterFrame
  have hp : IsPolyTime fun z =>
      !decide (decodeNat (afterFrame (firstFrame z)) = decodeNat (afterFrame (afterFrame z))) ||
        decide (decodeNat (firstFrame (firstFrame z)) = decodeNat (firstFrame (afterFrame z))) :=
    combine Bool.or (polyNotB (polyNatEq (F.comp T) (T.comp T)))
      (polyNatEq (F.comp F) (T.comp F))
  exact combine Bool.and (polyNatLt (T.comp T) (F.comp F)) (polyAllF hp T (F.comp T))

private theorem polyRawCheck {x w : List Bool → List Bool} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun z => rawCheck (x z) (w z) := by
  have F := polyFirstFrame
  have T := polyAfterFrame
  have n := hx.comp F
  have a := (hx.comp T).comp F
  have k := (hx.comp T).comp T
  have m := hw.comp F
  have rs := (hw.comp T).comp F
  have u := ((hw.comp T).comp T).comp F
  have d := ((hw.comp T).comp T).comp T
  have hshape := combine Bool.and (polyAllF (P := frameCountEq) (polyFrameCountEq F T) n a)
    (polyNatLt (polyConst []) k)
  have h₁ := combine Bool.and (polyFrameCountEq m a) (polyFrameCountEq m rs)
  have h₂ := combine Bool.and h₁ (polyOrdered polyId m rs)
  have h₃ := combine Bool.and h₂ (polyFrameCountEq n u)
  have h₄ := combine Bool.and h₃ (polyOrdered F (polyPack n (polyConst [])) u)
  have h₅ := combine Bool.and h₄ (polyAllF (P := fun s p =>
    decide (decodeNat (afterFrame p) < decodeNat (firstFrame s)) &&
      allF (fun p q => !decide (decodeNat (afterFrame p) = decodeNat (afterFrame q)) ||
        decide (decodeNat (firstFrame p) = decodeNat (firstFrame q))) p (afterFrame s))
      polyColumnValid (polyPack n u) u)
  have h₆ := combine Bool.and h₅ (polyNotB (polyFrameLt k d))
  have h₇ := combine Bool.and h₆ (polyAllF polyRowLoop (polyPack a (polyPack u d)) rs)
  exact combine Bool.and hshape (combine Bool.or (polyFrameCountEq (polyConst []) a) h₇)

private theorem polyVerifier : IsPolyTime verifier := by
  have hb : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp hb
  have w := polyAfterFrame.comp hb
  have hpair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hlist := polyDecodable_list hpair
  have hi : PolyDecodable ConsecutiveOnesMatrixAugmentationInstance :=
    polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_bool))
      polyDecodable_nat)
  have hc : PolyDecodable Certificate := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod hlist hlist))
  refine polyFromRaw
    (combine Bool.and (combine Bool.and (hi _ x) (hc _ w)) (polyRawCheck x w)) ?_
  rintro ⟨a, b⟩
  have he : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode]
  cases ha : bitDecode (α := ConsecutiveOnesMatrixAugmentationInstance) a <;>
    cases hw : bitDecode (α := Certificate) b <;> simp [verifier, ha, hw]

private def columnRecords {n : ℕ} (σ : Equiv.Perm (Fin n)) : List (ℕ × ℕ) :=
  List.ofFn fun j => (j.val, (σ j).val)

private theorem abstract_complete {i : ConsecutiveOnesMatrixAugmentationInstance}
    (hw : WellFormed i)
    (hf : CircularOnesMatrixAugmentationFeasible i) :
    ∃ σ : Equiv.Perm (Fin i.1), ∃ s : Finset (Fin i.2.1.length × Fin i.1),
      abstractCheck i (i.2.1.length, List.range i.2.1.length, columnRecords σ,
        s.toList.map fun p => (p.1.val, p.2.val)) = true := by
  classical
  obtain ⟨B, hkeep, hcost, σ, hσ⟩ := hf
  let s := Finset.univ.filter fun p : Fin i.2.1.length × Fin i.1 =>
    entry i p.1 p.2 = false ∧ B p.1 p.2 = true
  let d := s.toList.map fun p => (p.1.val, p.2.val)
  have he (r : Fin i.2.1.length) (c : Fin i.1) : augmented i d r c = B r c := by
    have hmem : (r.val, c.val) ∈ d ↔ (r, c) ∈ s := by
      simp only [d, List.mem_map, Finset.mem_toList, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨a, b⟩, hab, ha, hb⟩
        exact (Prod.ext (Fin.ext ha) (Fin.ext hb) : (a, b) = (r, c)) ▸ hab
      · intro h
        exact ⟨(r, c), h, rfl, rfl⟩
    rw [augmented_entry, Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, hmem]
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    cases h : entry i r c <;> simp [h, hkeep r c]
  refine ⟨σ, s, ?_⟩
  simp only [abstractCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true]
  refine ⟨hw, Or.inr ?_⟩
  refine ⟨⟨⟨⟨⟨⟨⟨True.intro, List.length_range⟩, ?_⟩, List.length_ofFn⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · by_cases hm : i.2.1.length = 0
    · exact Or.inl (by simp [hm])
    · right
      apply ascending_iff.mpr
      simp only [List.map_id]
      exact ⟨by simpa using hm, List.pairwise_lt_range, fun _ h => List.mem_range.mp h⟩
  · by_cases hn : i.1 = 0
    · left
      simp [columnRecords, hn]
    · right
      apply ascending_iff.mpr
      refine ⟨?_, ?_, ?_⟩
      · simpa [columnRecords, List.ofFn_eq_nil_iff] using hn
      · rw [columnRecords, List.map_ofFn]
        exact List.pairwise_ofFn.mpr fun _ _ h => h
      · intro p hp
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
        exact j.isLt
  · intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    refine ⟨(σ j).isLt, fun q hq => ?_⟩
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hq
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    exact or_iff_not_imp_left.mpr fun h => congrArg Fin.val (σ.injective (Fin.ext (not_not.mp h)))
  · simpa [d] using hcost
  · intro r hr
    let rr : Fin i.2.1.length := ⟨r, List.mem_range.mp hr⟩
    have transfer {b : Bool}
        (hb : CircularOnesSubmatrix.EntriesConsecutive (List.ofFn (B rr)) σ b) :
        interval i d (columnRecords σ) r b = true := by
      refine interval_iff.mpr fun p hp q hq t ht => ?_
      obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hp
      obtain ⟨e, rfl⟩ := List.mem_ofFn.mp hq
      obtain ⟨z, rfl⟩ := List.mem_ofFn.mp ht
      have lookup (j : Fin i.1) :
          (List.ofFn (B rr)).getD (σ j) false = augmented i d r (σ j) := by
        rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
        exact (he rr (σ j)).symm
      simpa only [lookup, Fin.le_def] using hb a e z
    exact (hσ rr).imp transfer transfer

private theorem dimensions_le {i : ConsecutiveOnesMatrixAugmentationInstance} {x : List Bool}
    (hx : bitDecode x = some i)
    (hw : WellFormed i) (hm : i.2.1.length ≠ 0) :
    i.2.1.length ≤ x.length ∧ i.1 ≤ x.length := by
  have hrows := decoded_middle_list_length_le hx
  obtain ⟨a, t, rfl, _, ht⟩ := decoded_pair_parts hx
  obtain ⟨rows, k, rfl, ha, _⟩ := decoded_pair_parts ht
  obtain ⟨row, hr⟩ := List.exists_mem_of_ne_nil i.2.1 (by simpa using hm)
  have hs := sum_le_of_decode (List.length (α := Bool))
    (fun _ _ h => decoded_list_length_le h) ha
  have hn := (hw.1 row hr).symm.le.trans
    ((List.le_sum_of_mem (List.mem_map_of_mem hr)).trans hs)
  simp only [List.length_append, length_delimit] at hrows ⊢
  exact ⟨hrows, by omega⟩

private theorem witness_length {i : ConsecutiveOnesMatrixAugmentationInstance} {x : List Bool}
    (hx : bitDecode x = some i)
    (hw : WellFormed i) (hm : i.2.1.length ≠ 0) (σ : Equiv.Perm (Fin i.1))
    (s : Finset (Fin i.2.1.length × Fin i.1)) :
    (bitEncode (i.2.1.length, List.range i.2.1.length, columnRecords σ,
      s.toList.map fun p => (p.1.val, p.2.val))).length ≤ 100 * (x.length + 1) ^ 3 := by
  obtain ⟨hr, hn⟩ := dimensions_le hx hw hm
  have hsize {a : ℕ} (ha : a ≤ x.length) : a.size ≤ x.length :=
    Nat.size_le.mpr (ha.trans_lt Nat.lt_two_pow_self)
  have hb {a b : ℕ} (ha : a ≤ x.length) (hc : b ≤ x.length) :
      (bitEncode (a, b)).length ≤ 3 * x.length + 1 := by
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    dsimp only
    have := hsize ha
    have := hsize hc
    omega
  have hR := list_nat_encode_length_le (List.range i.2.1.length) x.length
    (fun a ha => hsize ((List.mem_range.mp ha).le.trans hr))
  have hU := length_encode_list_le (columnRecords σ) (B := 3 * x.length + 1) (by
    intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    exact hb (j.isLt.le.trans hn) ((σ j).isLt.le.trans hn))
  have hD := length_encode_list_le (s.toList.map fun p => (p.1.val, p.2.val))
    (B := 3 * x.length + 1) (by
      intro p hp
      obtain ⟨⟨r, c⟩, _, rfl⟩ := List.mem_map.mp hp
      exact hb (r.isLt.le.trans hr) (c.isLt.le.trans hn))
  have hs : s.card ≤ x.length * x.length :=
    (show s.card ≤ i.2.1.length * i.1 by simpa using s.card_le_univ).trans
      (Nat.mul_le_mul hr hn)
  simp only [List.length_range] at hR
  simp only [columnRecords, List.length_ofFn] at hU
  simp only [List.length_map, Finset.length_toList] at hD
  have hR' := hR.trans (Nat.mul_le_mul_right _ hr)
  have hU' := hU.trans (Nat.mul_le_mul_right _ hn)
  have hD' := hD.trans (Nat.mul_le_mul_right _ hs)
  have hm' := hsize hr
  change (delimit (bitEncode i.2.1.length) ++
    (delimit (bitEncode (List.range i.2.1.length)) ++
      (delimit (bitEncode (columnRecords σ)) ++
        bitEncode (s.toList.map fun p => (p.1.val, p.2.val))))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
    columnRecords]
  nlinarith

private theorem bounded_complete {i : ConsecutiveOnesMatrixAugmentationInstance} {x : List Bool}
    (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : CircularOnesMatrixAugmentationFeasible i) :
    ∃ w : List Bool, w.length ≤ 100 * (x.length + 1) ^ 3 ∧ verifier (x, w) = true := by
  classical
  by_cases hm : i.2.1.length = 0
  · let v : Certificate := (0, [], [], [])
    refine ⟨bitEncode v, ?_, ?_⟩
    · change 3 ≤ 100 * (x.length + 1) ^ 3
      have hp : 0 < (x.length + 1) ^ 3 := pow_pos (by omega) _
      omega
    · rw [verifier, hx, bitDecode_bitEncode, rawCheck_decode hx (bitDecode_bitEncode v)]
      simpa [abstractCheck, hm, WellFormed] using hw
  obtain ⟨σ, s, hs⟩ := abstract_complete hw hf
  let v : Certificate := (i.2.1.length, List.range i.2.1.length, columnRecords σ,
    s.toList.map fun p => (p.1.val, p.2.val))
  refine ⟨bitEncode v, witness_length hx hw hm σ s, ?_⟩
  rw [verifier, hx, bitDecode_bitEncode, rawCheck_decode hx (bitDecode_bitEncode v)]
  simpa only [Option.isSome_some, Bool.true_and] using hs

/-- **CIRCULAR ONES MATRIX AUGMENTATION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem circularOnesMatrixAugmentation_mem_NP :
    circularOnesMatrixAugmentationDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 3, verifier, polyVerifier, fun x => ?_⟩
  cases hx : bitDecode (α := ConsecutiveOnesMatrixAugmentationInstance) x with
  | none => simp [circularOnesMatrixAugmentationDec, hx, verifier]
  | some i =>
    simp only [circularOnesMatrixAugmentationDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      simpa using bounded_complete hx hw hf
    · rintro ⟨w, _, h⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verifier, hx, hw] at h
      | some v =>
        apply abstract_sound (v := v)
        simpa only [verifier, hx, hw, Option.isSome_some, Bool.true_and,
          rawCheck_decode hx hw] using h

end MetaMathlibExt.Complexity.NPComplete.CircularOnesMatrixAugmentation
