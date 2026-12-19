/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeProcessorUnitJobShopDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Forall2
import Mathlib.Order.Fin.Basic

/-!
# Three-processor unit-time job-shop scheduling belongs to NP

A certificate lists one row per job, in input order, with a label and a list of
(processor, start time) pairs. Strictly increasing labels distinguish even jobs with identical
input data. A lockstep scan matches tasks to slots. Within each row start times increase;
between different rows we rule out repeated slots. Since lengths are one, comparisons suffice
both for non-overlap and for the deadline. All comparisons use decoded numbers, not equality
of their possibly noncanonical bit strings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitJobShop

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.JobShopScheduling
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan

private abbrev Row := ℕ × List (ℕ × ℕ)

private def Fits (d : ℕ) (job : List (ℕ × ℕ)) (r : Row) : Prop :=
  r.2.IsChain (fun a b => a.2 < b.2) ∧
    List.Forall₂ (fun t a => t.2 = a.1 ∧ a.2 < d) job r.2

private def Compatible (r s : Row) : Prop :=
  r.1 = s.1 ∨ ∀ a ∈ r.2, ∀ b ∈ s.2, a ≠ b

private def Valid (i : JobShopSchedulingInstance) (rs : List Row) : Prop :=
  List.Forall₂ (Fits i.2.2) i.2.1 rs ∧ rs.IsChain (fun r s => r.1 < s.1) ∧
    ∀ r ∈ rs, ∀ s ∈ rs, Compatible r s

private theorem unitLength {i : JobShopSchedulingInstance} (h : RestrictedWellFormed i)
    (t : Task i) : taskLength i t = 1 :=
  h.2 _ (List.get_mem _ t.1) _ (List.get_mem _ t.2)

private theorem increasing {α : Type} {l : List α} (f : α → ℕ)
    (h : l.IsChain fun a b => f a < f b) : StrictMono (fun k => f (l.get k)) := by
  let : Trans (fun a b => f a < f b) (fun a b => f a < f b) (fun a b => f a < f b) :=
    ⟨fun h₁ h₂ => lt_trans h₁ h₂⟩
  exact fun _ _ hlt => h.pairwise.rel_get_of_lt hlt

private theorem valid_sound {i : JobShopSchedulingInstance} {rs : List Row}
    (hw : RestrictedWellFormed i) (hv : Valid i rs) : JobShopSchedulingFeasible i := by
  obtain ⟨hfit, hlabels, hsep⟩ := hv
  let idx := Fin.cast hfit.length_eq
  let row := fun j => rs.get (idx j)
  have hr (j) : Fits i.2.2 (i.2.1.get j) (row j) := hfit.get j.isLt (idx j).isLt
  let col := fun j => Fin.cast (hr j).2.length_eq
  let slot := fun t : Task i => (row t.1).2.get (col t.1 t.2)
  have hs (t : Task i) : taskProcessor i t = (slot t).1 ∧ (slot t).2 < i.2.2 :=
    (hr t.1).2.get t.2.isLt (col t.1 t.2).isLt
  have hmono (j) : StrictMono (fun k => (slot ⟨j, k⟩).2) :=
    fun _ _ hlt => increasing Prod.snd (hr j).1 hlt
  refine ⟨fun t => (slot t).2, ?_, ?_, ?_, ?_⟩
  · intro t u hp ht
    have he : slot t = slot u := Prod.ext ((hs t).1.symm.trans (hp.trans (hs u).1)) ht
    have hl : (row t.1).1 = (row u.1).1 := by
      refine (hsep _ (rs.get_mem (idx t.1)) _ (rs.get_mem (idx u.1))).resolve_right ?_
      intro h
      exact h _ (List.get_mem _ (col t.1 t.2)) _ (List.get_mem _ (col u.1 u.2)) he
    have hij := (increasing Prod.fst hlabels).injective hl
    have hj : t.1 = u.1 := Fin.ext (congrArg (@Fin.val rs.length) hij)
    obtain ⟨j, k⟩ := t
    obtain ⟨j', k'⟩ := u
    change j = j' at hj
    subst j'
    exact congrArg (fun a => (⟨j, a⟩ : Task i)) ((hmono j).injective ht)
  · intro t u _ hlt
    rw [unitLength hw]
    exact hlt
  · intro j k k' he
    rw [unitLength hw]
    exact hmono j (show k < k' by omega)
  · intro j k _
    rw [unitLength hw]
    exact (hs ⟨j, k⟩).2

private def scheduleRows (i : JobShopSchedulingInstance) (σ : Task i → ℕ) : List Row :=
  List.ofFn fun j : Fin i.2.1.length =>
    (j.val, List.ofFn fun k : Fin (i.2.1.get j).length =>
      (taskProcessor i ⟨j, k⟩, σ ⟨j, k⟩))

private theorem valid_complete {i : JobShopSchedulingInstance} (hw : RestrictedWellFormed i)
    (σ : Task i → ℕ)
    (hinj : ∀ t u, taskProcessor i t = taskProcessor i u → σ t = σ u → t = u)
    (hstep : ∀ j (k k' : Fin (i.2.1.get j).length), k'.val = k.val + 1 →
      σ ⟨j, k⟩ + taskLength i ⟨j, k⟩ ≤ σ ⟨j, k'⟩)
    (hend : ∀ j (k : Fin (i.2.1.get j).length), k.val + 1 = (i.2.1.get j).length →
      σ ⟨j, k⟩ + taskLength i ⟨j, k⟩ ≤ i.2.2) :
    Valid i (scheduleRows i σ) ∧ ∀ t, σ t < i.2.2 := by
  have hinc (j) : StrictMono (fun k => σ ⟨j, k⟩) := by
    have aux {n : ℕ} (f : Fin n → ℕ) (h : ∀ k k' : Fin n, k'.val = k.val + 1 → f k < f k') :
        StrictMono f := by
      cases n with
      | zero => exact fun k => Fin.elim0 k
      | succ n => exact Fin.strictMono_iff_lt_succ.mpr fun k => h _ _ rfl
    apply aux
    intro k k' he
    have hs := hstep j k k' he
    rw [unitLength hw] at hs
    exact hs
  have hd (t : Task i) : σ t < i.2.2 := by
    obtain ⟨j, k⟩ := t
    have hk := k.isLt
    let last : Fin (i.2.1.get j).length := ⟨(i.2.1.get j).length - 1, by omega⟩
    have hl := hend j last (Nat.sub_add_cancel (Nat.zero_lt_of_lt hk))
    rw [unitLength hw] at hl
    have hle : k ≤ last := Nat.le_sub_one_of_lt hk
    exact lt_of_le_of_lt ((hinc j).monotone hle) hl
  refine ⟨⟨?_, ?_, ?_⟩, hd⟩
  · apply List.forall₂_of_length_eq_of_get (by simp [scheduleRows])
    intro n hn hn'
    simp only [scheduleRows, List.get_eq_getElem, List.getElem_ofFn]
    refine ⟨List.Pairwise.isChain (List.pairwise_ofFn.mpr (fun _ _ h => hinc ⟨n, hn⟩ h)), ?_⟩
    apply List.forall₂_of_length_eq_of_get (by simp)
    intro k hk hk'
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    exact ⟨rfl, hd _⟩
  · exact List.Pairwise.isChain (List.pairwise_ofFn.mpr fun _ _ h => h)
  · intro r hr s hs
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨j', rfl⟩ := List.mem_ofFn.mp hs
    apply or_iff_not_imp_left.mpr
    intro h a ha b hb he
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨k', rfl⟩ := List.mem_ofFn.mp hb
    exact h (congrArg (fun t : Task i => t.1.val)
      (hinj ⟨j, k⟩ ⟨j', k'⟩ (congrArg Prod.fst he) (congrArg Prod.snd he)))

/-! ### Checks on framed lists -/

private theorem every_iff {α : Type} [BitstringEncoding α] {x c : Bits} {l : List α}
    (hx : bitDecode x = some l) {p : Bits → Bits → Bool} {P : α → Prop}
    (hp : ∀ b a, bitDecode b = some a → (p c b = true ↔ P a)) :
    allF p c x = true ↔ ∀ a ∈ l, P a := by
  classical
  rw [allF_decode (Q := fun a => decide (P a)) hx
    (fun b a h => Bool.eq_iff_iff.mpr (by simp [hp b a h]))]
  simp [List.all_eq_true]

private theorem aligned_iff {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {x y c : Bits} {l : List α} {m : List β} (hx : bitDecode x = some l)
    (hy : bitDecode y = some m) {p : Bits → Bits → Bits → Bool} {P : α → β → Prop}
    (hp : ∀ b d a e, bitDecode b = some a → bitDecode d = some e → (p c b d = true ↔ P a e)) :
    all2 p c x y = true ↔ List.Forall₂ P l m := by
  classical
  rw [all2_decode (Q := fun a e => decide (P a e)) hx hy
    (fun b d a e h k => Bool.eq_iff_iff.mpr (by simp [hp b d a e h k])),
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.forall₂_iff_zip]
  simp only [Prod.forall, decide_eq_true_eq]

-- Shift one copy by one frame. Empty payloads are boundary markers: every actual element
-- here is a pair, so even the pair with both fields empty has a delimiter.
private def adjacent (p : Bits → Bits → Bool) (x : Bits) : Bool :=
  all2 (fun _ a b => a.isEmpty || b.isEmpty || p a b) []
    (delimit [] ++ x) (x ++ delimit [])

private theorem adjacent_iff {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {x : Bits} {l : List (α × β)} (hx : bitDecode x = some l) {p : Bits → Bits → Bool}
    {P : (α × β) → (α × β) → Prop}
    (hp : ∀ b d a e, bitDecode b = some a → bitDecode d = some e → (p b d = true ↔ P a e)) :
    adjacent p x = true ↔ l.IsChain P := by
  have nonempty {b : Bits} {a : α × β} (h : bitDecode b = some a) : b.isEmpty = false := by
    obtain ⟨u, v, rfl, -, -⟩ := decoded_pair_parts h
    cases u <;> rfl
  have shift {bs : List Bits} {as : List (α × β)}
      (h : List.Forall₂ (fun b a => bitDecode b = some a) bs as)
      (b : Bits) (a : α × β) (hb : bitDecode b = some a) :
      (((b :: bs).zip (bs ++ [[]])).all fun z =>
        z.1.isEmpty || z.2.isEmpty || p z.1 z.2) = true ↔ (a :: as).IsChain P := by
    induction h generalizing b a with
    | nil => simp
    | @cons d e ds es hd _ ih =>
      simp only [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
        nonempty hb, nonempty hd, Bool.false_or, hp _ _ _ _ hb hd, ih d e hd,
        List.isChain_cons_cons]
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some l at hx
  obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.mp hx
  unfold adjacent
  rw [blocks_decode_sound hbs,
    show delimit [] ++ (bs.map delimit).flatten = (([] :: bs).map delimit).flatten by simp,
    show (bs.map delimit).flatten ++ delimit [] = ((bs ++ [[]]).map delimit).flatten by simp,
    all2_frames]
  cases List.mapM_eq_some_iff_forall₂.mp hm with
  | nil => simp
  | cons hb h => simp [shift h _ _ hb]

private theorem polyAdjacent {p : Bits → Bits → Bool}
    (hp : IsPolyTime fun s => p (firstFrame (afterFrame s)) (afterFrame (afterFrame s)))
    {x : Bits → Bits} (hx : IsPolyTime x) : IsPolyTime fun s => adjacent p (x s) := by
  apply polyAll2 (P := fun _ a b => a.isEmpty || b.isEmpty || p a b) _ (polyConst [])
    (polyPack (polyConst []) hx) (polyAppend hx (polyConst (delimit [])))
  exact combine Bool.or (combine Bool.or ((polyAfterFrame.comp polyFirstFrame).comp polyIsEmpty)
    ((polyAfterFrame.comp polyAfterFrame).comp polyIsEmpty)) hp

/-! ### The verifier and its interpretation -/

private def leftN (p : Bits) := decodeNat (firstFrame p)
private def rightN (p : Bits) := decodeNat (afterFrame p)

private def jobOK (_ j : Bits) : Bool :=
  frameLt [] j &&
    adjacent (fun a b => !decide (rightN a = rightN b)) j &&
    allF (fun _ t => decide (leftN t = 1) && decide (0 < rightN t) &&
      !decide (3 < rightN t)) [] j

private def fitsB (d j r : Bits) : Bool :=
  adjacent (fun a b => decide (rightN a < rightN b)) (afterFrame r) &&
    all2 (fun D t a => decide (rightN t = leftN a) && decide (rightN a < decodeNat D))
      d j (afterFrame r)

private def separateB (r s : Bits) : Bool :=
  decide (leftN r = leftN s) ||
    allF (fun slots a => allF (fun u v =>
      !(decide (leftN u = leftN v) && decide (rightN u = rightN v))) a slots)
      (afterFrame s) (afterFrame r)

private def check (x w : Bits) : Bool :=
  let jobs := firstFrame (afterFrame x)
  let d := afterFrame (afterFrame x)
  (decide (leftN x = 3) && decide (0 < decodeNat d) && allF jobOK [] jobs) &&
    (all2 fitsB d jobs w && adjacent (fun r s => decide (leftN r < leftN s)) w &&
      allF (fun rows r => allF separateB r rows) w w)

private def verify (z : Bits × Bits) : Bool :=
  (bitDecode (α := JobShopSchedulingInstance) z.1).isSome &&
    (bitDecode (α := List Row) z.2).isSome && check z.1 z.2

private theorem numbers {x : Bits} {a : ℕ × ℕ} (h : bitDecode x = some a) :
    leftN x = a.1 ∧ rightN x = a.2 :=
  ⟨Option.some.inj (decode_pair_fields h).1, Option.some.inj (decode_pair_fields h).2⟩

private theorem jobOK_iff {j : Bits} {ts : List (ℕ × ℕ)} (hj : bitDecode j = some ts) :
    jobOK [] j = true ↔ (ts ≠ [] ∧ ts.IsChain (fun a b => a.2 ≠ b.2)) ∧
      ∀ t ∈ ts, (t.1 = 1 ∧ 0 < t.2) ∧ t.2 ≤ 3 := by
  unfold jobOK
  rw [Bool.and_eq_true, Bool.and_eq_true, frameLt_decode hj, decide_eq_true_eq]
  refine and_congr (and_congr ?_ (adjacent_iff hj ?_)) (every_iff hj ?_)
  · exact List.length_pos_iff
  · intro b d a e hb he
    simp [(numbers hb).2, (numbers he).2]
  · intro b a hb
    simp [(numbers hb).1, (numbers hb).2]

private theorem fitsB_iff {d j r : Bits} {ts : List (ℕ × ℕ)} {s : Row}
    (hj : bitDecode j = some ts) (hr : bitDecode r = some s) :
    fitsB d j r = true ↔ Fits (decodeNat d) ts s := by
  have hs := (decode_pair_fields hr).2
  rw [fitsB, Bool.and_eq_true, Fits]
  refine and_congr (adjacent_iff hs ?_) (aligned_iff hj hs ?_)
  · intro b c a e hb he
    simp [(numbers hb).2, (numbers he).2]
  · intro b c a e hb he
    simp [(numbers hb).2, (numbers he).1, (numbers he).2]

private theorem separateB_iff {r s : Bits} {u v : Row} (hr : bitDecode r = some u)
    (hs : bitDecode s = some v) : separateB r s = true ↔ Compatible u v := by
  obtain ⟨hu, hu'⟩ := decode_pair_fields hr
  obtain ⟨hv, hv'⟩ := decode_pair_fields hs
  rw [separateB, Bool.or_eq_true, decide_eq_true_eq, Compatible]
  refine or_congr ?_ (every_iff hu' ?_)
  · rw [show leftN r = u.1 from Option.some.inj hu, show leftN s = v.1 from Option.some.inj hv]
  · intro b a hb
    refine every_iff hv' ?_
    intro d e he
    simp only [(numbers hb).1, (numbers hb).2, (numbers he).1, (numbers he).2,
      Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not,
      ne_eq, Prod.ext_iff, not_and]

private theorem check_iff {x w : Bits} {i : JobShopSchedulingInstance} {rs : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some rs) :
    check x w = true ↔ RestrictedWellFormed i ∧ Valid i rs := by
  obtain ⟨hm, hrest⟩ := decode_pair_fields hx
  obtain ⟨hj, hd⟩ := decode_pair_fields hrest
  have hm' : leftN x = i.1 := Option.some.inj hm
  have hd' : decodeNat (afterFrame (afterFrame x)) = i.2.2 := Option.some.inj hd
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, hm', hd']
  refine and_congr ?_ ?_
  · rw [every_iff hj (fun _ _ h => jobOK_iff h)]
    constructor
    · rintro ⟨⟨h3, hpos⟩, h⟩
      have hu : ∀ job ∈ i.2.1, ∀ t ∈ job, t.1 = 1 := fun j hj t ht => (h j hj).2 t ht |>.1.1
      refine ⟨⟨⟨by omega, fun j hj => (h j hj).1.1, ?_, fun j hj => (h j hj).1.2, hpos⟩,
        h3, 1, hu⟩, hu⟩
      intro j hj t ht
      exact ⟨((h j hj).2 t ht).1.2, h3.symm ▸ ((h j hj).2 t ht).2⟩
    · rintro ⟨⟨⟨-, hn, hp, hc, hpos⟩, h3, -⟩, hu⟩
      refine ⟨⟨h3, hpos⟩, fun j hj => ⟨⟨hn j hj, hc j hj⟩, fun t ht => ?_⟩⟩
      exact ⟨⟨hu j hj t ht, (hp j hj t ht).1⟩, (hp j hj t ht).2.trans_eq h3⟩
  · rw [and_assoc, Valid]
    refine and_congr (aligned_iff hj hw ?_) (and_congr (adjacent_iff hw ?_) (every_iff hw ?_))
    · intro b d a e hb he
      rw [fitsB_iff hb he, hd']
    · intro b d a e hb he
      rw [decide_eq_true_eq, show leftN b = a.1 from Option.some.inj (decode_pair_fields hb).1,
        show leftN d = e.1 from Option.some.inj (decode_pair_fields he).1]
    · intro b a hb
      exact every_iff hw fun _ _ he => separateB_iff hb he

/-! ### Running time on arbitrary input and witness strings -/

private theorem polyCheck {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun z => check (x z) (w z) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have z := polyConst []
  have one := polyConst [true]
  have three := polyConst [true, true]
  have l := a.comp f
  have r := a.comp a
  have jobs := (hx.comp a).comp f
  have d := (hx.comp a).comp a
  have hj : IsPolyTime fun s => jobOK (firstFrame s) (afterFrame s) := by
    unfold jobOK
    refine combine Bool.and (combine Bool.and (polyFrameLt z a) (polyAdjacent ?_ a))
      (polyAllF (P := fun _ t => decide (leftN t = 1) && decide (0 < rightN t) &&
        !decide (3 < rightN t)) ?_ z a)
    · exact polyNotB (polyNatEq (l.comp a) (r.comp a))
    · exact combine Bool.and (combine Bool.and (polyNatEq l one) (polyNatLt z r))
        (polyNotB (polyNatLt three r))
  have hfit : IsPolyTime fun s => fitsB (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
    unfold fitsB
    refine combine Bool.and (polyAdjacent ?_ (r.comp a)) (polyAll2
      (P := fun D t b => decide (rightN t = leftN b) && decide (rightN b < decodeNat D))
      ?_ f l (r.comp a))
    · exact polyNatLt (l.comp a) (r.comp a)
    · exact combine Bool.and (polyNatEq (l.comp a) (r.comp f)) (polyNatLt (r.comp a) f)
  have hsep : IsPolyTime fun s => separateB (firstFrame s) (afterFrame s) := by
    have diff := polyNotB (combine Bool.and (polyNatEq (f.comp f) l) (polyNatEq (f.comp a) r))
    have scan := polyAllF (P := fun u v =>
      !(decide (leftN u = leftN v) && decide (rightN u = rightN v))) diff a f
    exact combine Bool.or (polyNatEq (f.comp f) l) (polyAllF (P := fun slots b =>
      allF (fun u v => !(decide (leftN u = leftN v) && decide (rightN u = rightN v))) b slots)
      scan r (f.comp a))
  have hall := polyAllF (P := fun rows b => allF separateB b rows) (polyAllF hsep a f) hw hw
  have hlabels := polyAdjacent (p := fun u v => decide (leftN u < leftN v))
    (polyNatLt (l.comp f) (r.comp f)) hw
  exact combine Bool.and (combine Bool.and (combine Bool.and (polyNatEq (hx.comp f) three)
    (polyNatLt z d)) (polyAllF hj z jobs)) (combine Bool.and (combine Bool.and
      (polyAll2 hfit d jobs hw) hlabels) hall)

private theorem verify_poly : IsPolyTime verify := by
  have slots := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have input := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list slots) polyDecodable_nat)
  have rows := polyDecodable_list (polyDecodable_prod polyDecodable_nat slots)
  have unframe : IsPolyTime unframeBits := polyBlocks _ _ _
  have left := polyFirstFrame.comp unframe
  have right := polyAfterFrame.comp unframe
  refine polyFromRaw (combine Bool.and (combine Bool.and (input _ left) (rows _ right))
    (polyCheck left right)) ?_
  rintro ⟨x, w⟩
  simp only [Function.comp_apply, show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w
    from rfl, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

/-! ### Size of the witness constructed from a schedule -/

private theorem table_length {α : Type} [BitstringEncoding α] {k n m : ℕ} (f : Fin k → α)
    (hk : k ≤ n) (hf : ∀ i, (bitEncode (f i)).length ≤ m) :
    (bitEncode (List.ofFn f)).length ≤ n * (2 * m + 1) := by
  let frames := ((List.ofFn f).map bitEncode).map delimit
  change frames.flatten.length ≤ _
  rw [List.length_flatten]
  refine (List.sum_le_length_nsmul _ (2 * m + 1) ?_).trans ?_
  · intro a ha
    simp only [frames, List.mem_map, List.mem_ofFn] at ha
    obtain ⟨_, ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := ha
    rw [length_delimit]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hf i)) 1
  · simpa [frames] using Nat.mul_le_mul_right (2 * m + 1) hk

private theorem rows_length {x : Bits} {i : JobShopSchedulingInstance}
    (hx : bitDecode x = some i) (hw : RestrictedWellFormed i) {σ : Task i → ℕ}
    (hd : ∀ t, σ t < i.2.2) :
    (bitEncode (scheduleRows i σ)).length ≤
      x.length * (2 * (2 * x.length + 1 + x.length * (2 * (x.length + 6) + 1)) + 1) := by
  have nj := decoded_middle_list_length_le hx
  have ht := (decode_pair_fields (decode_pair_fields hx).2).2
  have htotal : i.2.1.flatten.length ≤ x.length := by
    obtain ⟨p, r, he, -, hr⟩ := decoded_pair_parts hx
    obtain ⟨q, d, he', hq, -⟩ := decoded_pair_parts hr
    rw [List.length_flatten]
    refine (sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hq).trans ?_
    rw [he, he']
    simp only [List.length_append, length_delimit]
    omega
  have hsize : i.2.2.size ≤ x.length + 1 := by
    have hs := Cslib.Complexity.FramedCNF.length_normalizeNat_le (afterFrame (afterFrame x))
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, show decodeNat (afterFrame (afterFrame x)) = i.2.2
        from Option.some.inj ht] at hs
    exact hs.trans (Nat.add_le_add_right
      ((length_afterFrame_le _).trans (length_afterFrame_le _)) 1)
  unfold scheduleRows
  refine table_length _ nj fun j => ?_
  have hlabel : j.val.size ≤ x.length := Nat.size_le.mpr
    ((j.isLt.trans_le nj).trans Nat.lt_two_pow_self)
  have nk := (List.sublist_flatten_of_mem (i.2.1.get_mem j)).length_le.trans htotal
  change (delimit (bitEncode j.val) ++ bitEncode (List.ofFn _)).length ≤ _
  rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  refine Nat.add_le_add (by omega) (table_length _ nk fun k => ?_)
  rw [BinaryNatEncoding.bitEncode_pair_nat_length]
  have hp : taskProcessor i ⟨j, k⟩ ≤ 3 :=
    (hw.1.1.2.2.1 _ (List.get_mem _ j) _ (List.get_mem _ k)).2.trans_eq hw.1.2.1
  have hproc : (taskProcessor i ⟨j, k⟩).size ≤ 2 := (Nat.size_le_size hp).trans (by decide)
  have htime := (Nat.size_le_size (hd ⟨j, k⟩).le).trans hsize
  dsimp only
  omega

/-- **JOB-SHOP SCHEDULING belongs to NP with `m = 3` processors when every task has length `1`
(`J3|p_ij=1|C_max`).** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem threeProcessorUnitJobShop_mem_NP :
    threeProcessorUnitJobShopDec ∈ Cslib.Complexity.NP := by
  classical
  let n := Polynomial.X (R := ℕ)
  refine ⟨n * (2 * (2 * n + 1 + n * (2 * (n + 6) + 1)) + 1), verify, verify_poly, fun x => ?_⟩
  cases hx : bitDecode (α := JobShopSchedulingInstance) x with
  | none => simp [threeProcessorUnitJobShopDec, hx, verify]
  | some i =>
    simp only [threeProcessorUnitJobShopDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, hinj, -, hstep, hend⟩
      obtain ⟨hv, hd⟩ := valid_complete hw σ hinj hstep hend
      refine ⟨bitEncode (scheduleRows i σ), ?_, ?_⟩
      · simpa [n] using rows_length hx hw hd
      · simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
        exact (check_iff hx (bitDecode_bitEncode _)).mpr ⟨hw, hv⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Row) w with
      | none => simp [verify, hw] at hv
      | some rs =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and] at hv
        obtain ⟨h, hvalid⟩ := (check_iff hx hw).mp hv
        exact ⟨h, valid_sound h hvalid⟩

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitJobShop
