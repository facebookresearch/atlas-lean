/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitMultipleIntervalRecognitionDefs
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith

/-!
# Unit multiple interval recognition belongs to NP

Keep just one intersecting pair of intervals per edge. Missing slots, including every slot
of an isolated vertex, can be filled far apart to the left. This avoids enumerating the
binary vertex count. To avoid real witnesses, rank the integer parts of **both** endpoints
and separately rank their fractional parts. The resulting grid preserves endpoint comparisons
and gives all intervals the same positive integer length.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitMultipleIntervalRecognition

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)

/-! ### A finite grid for closed unit intervals -/

private def belowCount {α : Type} [LinearOrder α] (S : Finset α) (x : α) : ℕ :=
  (S.filter (· < x)).card

private theorem belowCount_lt {α : Type} [LinearOrder α] {S : Finset α} {x y : α}
    (hx : x ∈ S) (h : x < y) : belowCount S x < belowCount S y := by
  apply Finset.card_lt_card
  refine ⟨fun z hz => Finset.mem_filter.mpr ?_, fun hs => ?_⟩
  · exact (Finset.mem_filter.mp hz).imp_right (fun hz' => hz'.trans h)
  · exact lt_irrefl x (Finset.mem_filter.mp (hs (Finset.mem_filter.mpr ⟨hx, h⟩))).2

private theorem grid (S : Finset ℝ) :
    ∃ (k : ℕ) (f : ℝ → ℕ), 0 < k ∧ k ≤ 2 * S.card + 1 ∧
      (∀ x ∈ S, f x + k ≤ (2 * S.card + 1) ^ 2) ∧
      ∀ x ∈ S, ∀ y ∈ S, f x ≤ f y + k ↔ x ≤ y + 1 := by
  classical
  let T := S ∪ S.image (· + 1)
  let I := T.image Int.floor
  let F := T.image Int.fract
  let k := T.card + 1
  let f := fun x : ℝ => belowCount I ⌊x⌋ * k + belowCount F (Int.fract x)
  have hT : T.card ≤ 2 * S.card := by
    rw [two_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
  have hfrac (x : ℝ) : belowCount F (Int.fract x) < k :=
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans Finset.card_image_le)
  have hstep (x : ℝ) (hx : x ∈ S) : f (x + 1) = f x + k := by
    have hI : ⌊x⌋ ∈ I := Finset.mem_image_of_mem _ (Finset.mem_union_left _ hx)
    have he : I.filter (· < ⌊x⌋ + 1) = insert ⌊x⌋ (I.filter (· < ⌊x⌋)) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert]
      by_cases hz : z = ⌊x⌋
      · simp [hz, hI]
      · have : z < ⌊x⌋ + 1 ↔ z < ⌊x⌋ := by omega
        simp [this, hz]
    have hnot : ⌊x⌋ ∉ I.filter (· < ⌊x⌋) := by simp
    simp only [f, Int.floor_add_one, Int.fract_add_one, belowCount, he,
      Finset.card_insert_of_notMem hnot, Nat.add_mul, one_mul]
    omega
  have hmono : StrictMonoOn f T := by
    intro x hx y _ hxy
    have hl := Int.floor_mono hxy.le
    rcases hl.eq_or_lt with he | ht
    · have hfr : Int.fract x < Int.fract y := by
        unfold Int.fract
        rw [he]
        exact sub_lt_sub_right hxy _
      exact Nat.add_lt_add_of_le_of_lt (by rw [he])
        (belowCount_lt (Finset.mem_image_of_mem _ hx) hfr)
    · have hr := belowCount_lt (S := I) (Finset.mem_image_of_mem _ hx) ht
      have hm := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hr)
      rw [Nat.succ_mul] at hm
      exact (Nat.add_lt_add_left (hfrac x) _).trans_le (hm.trans (Nat.le_add_right _ _))
  refine ⟨k, f, Nat.succ_pos _, Nat.succ_le_succ hT, ?_, ?_⟩
  · intro x hx
    rw [← hstep x hx]
    have hb : belowCount I ⌊x + 1⌋ ≤ T.card :=
      (Finset.card_filter_le _ _).trans Finset.card_image_le
    calc
      f (x + 1) ≤ T.card * k + k := Nat.add_le_add (Nat.mul_le_mul_right k hb) (hfrac _).le
      _ = k ^ 2 := by rw [pow_two, show k = T.card + 1 from rfl, Nat.succ_mul]
      _ ≤ _ := Nat.pow_le_pow_left (Nat.succ_le_succ hT) _
  · intro x hx y hy
    rw [← hstep y hy]
    exact hmono.le_iff_le (Finset.mem_union_left _ hx)
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy))

private def Near (x y : ℝ) : Prop := x ≤ y + 1 ∧ y ≤ x + 1

private theorem meet_iff (x y : ℝ) :
    (Set.Icc x (x + 1) ∩ Set.Icc y (y + 1)).Nonempty ↔ Near x y := by
  rw [Set.Icc_inter_Icc, Set.nonempty_Icc, sup_le_iff, le_inf_iff, le_inf_iff]
  simp [Near]

private theorem unions_iff {d : ℕ} (x y : Fin d → ℝ) :
    ((⋃ j, Set.Icc (x j) (x j + 1)) ∩ (⋃ j, Set.Icc (y j) (y j + 1))).Nonempty ↔
      ∃ j l, Near (x j) (y l) := by
  rw [Set.iUnion_inter]
  simp only [Set.inter_iUnion, Set.nonempty_iUnion, meet_iff]

/-! ### Sparse certificates -/

-- Each key (vertex, slot) names a closed interval by its two scaled endpoints.
private abbrev SlotKey := ℕ × ℕ
private abbrev IntervalRow := SlotKey × ℕ × ℕ

-- A common denominator and the intervals used to witness the edges.
private abbrev Cert := ℕ × List IntervalRow

private def Meet (r s : IntervalRow) : Prop := r.2.1 ≤ s.2.2 ∧ s.2.1 ≤ r.2.2

private def Linked (E : List (ℕ × ℕ)) (p q : SlotKey) : Prop :=
  (p.1, q.1) ∈ E ∨ (q.1, p.1) ∈ E

-- Repetitions of a key must agree. A meeting of distinct keys needs an edge, which
-- excludes contact between slots of one vertex since the input has no loops. Conversely
-- each edge must have a meeting. Extra keys outside the vertex range can simply be ignored.
private def Valid (d : ℕ) (E : List (ℕ × ℕ)) (k : ℕ) (R : List IntervalRow) : Prop :=
  0 < k ∧ (∀ r ∈ R, r.1.2 < d ∧ r.2.1 + k = r.2.2) ∧
  (∀ r ∈ R, ∀ s ∈ R, (r.1 = s.1 → r.2.1 = s.2.1) ∧
    (Meet r s → r.1 = s.1 ∨ Linked E r.1 s.1)) ∧
  ∀ e ∈ E, ∃ r ∈ R, ∃ s ∈ R, r.1.1 = e.1 ∧ s.1.1 = e.2 ∧ Meet r s

private theorem complete {n d : ℕ} {E : List (ℕ × ℕ)} (hw : WellFormed (n, E))
    (hf : UnitMultipleIntervalRecognitionFeasible d (n, E)) :
    ∃ k R, Valid d E k R ∧ R.length = 2 * E.length ∧ k ≤ 4 * E.length + 1 ∧
      ∀ r ∈ R, r.1.1 < n ∧ r.2.2 ≤ (4 * E.length + 1) ^ 2 := by
  classical
  obtain ⟨l, hdis, hadj⟩ := hf
  let L (a : Fin n × Fin d) := l a.1 a.2
  have hsel (e : {e // e ∈ E}) : ∃ a b : Fin n × Fin d,
      a.1.val = e.val.1 ∧ b.1.val = e.val.2 ∧ Near (L a) (L b) := by
    obtain ⟨hu, hv, hne, -⟩ := hw.2 _ e.property
    let u : Fin n := ⟨e.val.1, hu⟩
    let v : Fin n := ⟨e.val.2, hv⟩
    have huv : u ≠ v := fun h => hne (congrArg Fin.val h)
    obtain ⟨j, j', h⟩ := (unions_iff _ _).mp ((hadj u v huv).mp ⟨huv, Or.inl e.property⟩)
    exact ⟨(u, j), (v, j'), rfl, rfl, h⟩
  choose a b hab using hsel
  let A := E.attach.flatMap fun e => [a e, b e]
  have hA : A.length = 2 * E.length := by simp [A, List.length_flatMap, Nat.mul_comm]
  let S := (A.map L).toFinset
  have hS : S.card ≤ 2 * E.length := (List.toFinset_card_le _).trans (by simp [hA])
  have mem (x) (hx : x ∈ A) : L x ∈ S := List.mem_toFinset.mpr (List.mem_map_of_mem hx)
  obtain ⟨k, f, hk, hk', hbound, hcmp⟩ := grid S
  let row (x : Fin n × Fin d) : IntervalRow := ((x.1, x.2), f (L x), f (L x) + k)
  have hm (x) (hx : x ∈ A) (y) (hy : y ∈ A) : Meet (row x) (row y) ↔ Near (L x) (L y) :=
    and_congr (hcmp _ (mem x hx) _ (mem y hy)) (hcmp _ (mem y hy) _ (mem x hx))
  refine ⟨k, A.map row, ⟨hk, ?_, ?_, ?_⟩, by simp [hA], by omega, ?_⟩
  · simp only [List.forall_mem_map]
    exact fun x _ => ⟨x.2.isLt, rfl⟩
  · simp only [List.forall_mem_map]
    rintro ⟨u, j⟩ hx ⟨v, j'⟩ hy
    constructor
    · intro he
      have huv : u = v := Fin.ext (congrArg Prod.fst he)
      have hj : j = j' := Fin.ext (congrArg Prod.snd he)
      rw [huv, hj]
    · intro h
      have hnear := (hm _ hx _ hy).mp h
      by_cases huv : u = v
      · subst v
        by_cases hj : j = j'
        · subst j'; exact Or.inl rfl
        exact False.elim (Set.not_disjoint_iff_nonempty_inter.mpr
          ((meet_iff _ _).mpr hnear) (hdis u j j' hj))
      exact Or.inr ((hadj u v huv).mpr ((unions_iff _ _).mpr ⟨j, j', hnear⟩)).2
  · intro e he
    let t : {e // e ∈ E} := ⟨e, he⟩
    have ha : a t ∈ A := List.mem_flatMap.mpr ⟨t, List.mem_attach _ _, by simp⟩
    have hb : b t ∈ A := List.mem_flatMap.mpr ⟨t, List.mem_attach _ _, by simp⟩
    exact ⟨_, List.mem_map_of_mem ha, _, List.mem_map_of_mem hb, (hab t).1, (hab t).2.1,
      (hm _ ha _ hb).mpr (hab t).2.2⟩
  · simp only [List.forall_mem_map]
    exact fun x hx => ⟨x.1.isLt, (hbound _ (mem _ hx)).trans (Nat.pow_le_pow_left (by omega) _)⟩

private theorem sound {n d k : ℕ} {E : List (ℕ × ℕ)} {R : List IntervalRow}
    (hw : WellFormed (n, E))
    (h : Valid d E k R) : UnitMultipleIntervalRecognitionFeasible d (n, E) := by
  classical
  obtain ⟨hk, hrow, hpair, hcov⟩ := h
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let P (p : SlotKey) := ∃ r ∈ R, r.1 = p
  let fresh (p : SlotKey) : ℝ := -2 * ((Nat.pair p.1 p.2 : ℝ) + 1)
  let pos (p : SlotKey) : ℝ := if h : P p then (h.choose.2.1 : ℝ) / k else fresh p
  have atRow (r) (hr : r ∈ R) : pos r.1 = (r.2.1 : ℝ) / k := by
    have h : P r.1 := ⟨r, hr, rfl⟩
    rw [show pos r.1 = _ from dite_eq_left h, (hpair _ h.choose_spec.1 r hr).1 h.choose_spec.2]
  have cmp (r) (hr : r ∈ R) (s) (hs : s ∈ R) : pos r.1 ≤ pos s.1 + 1 ↔ r.2.1 ≤ s.2.2 := by
    rw [atRow r hr, atRow s hs, ← (hrow s hs).2, div_le_iff₀ hk', add_mul,
      div_mul_cancel₀ _ hk'.ne', one_mul]
    exact_mod_cast Iff.rfl
  have allowed (p q) (h : Near (pos p) (pos q)) : p = q ∨ Linked E p q := by
    have hf (a) : fresh a ≤ -2 := by
      unfold fresh
      linarith [Nat.cast_nonneg (α := ℝ) (Nat.pair a.1 a.2)]
    by_cases hp : P p
    · obtain ⟨r, hr, rfl⟩ := hp
      by_cases hq : P q
      · obtain ⟨s, hs, rfl⟩ := hq
        exact (hpair r hr s hs).2 ⟨(cmp r hr s hs).mp h.1, (cmp s hs r hr).mp h.2⟩
      · have h₁ := h.1
        rw [atRow r hr, show pos q = fresh q from dite_eq_right hq] at h₁
        linarith [hf q, div_nonneg (Nat.cast_nonneg (α := ℝ) r.2.1) hk'.le]
    · by_cases hq : P q
      · obtain ⟨s, hs, rfl⟩ := hq
        have h₂ := h.2
        rw [atRow s hs, show pos p = fresh p from dite_eq_right hp] at h₂
        linarith [hf p, div_nonneg (Nat.cast_nonneg (α := ℝ) s.2.1) hk'.le]
      · rw [show pos q = fresh q from dite_eq_right hq,
          show pos p = fresh p from dite_eq_right hp] at h
        unfold Near fresh at h
        left
        suffices Nat.pair p.1 p.2 = Nat.pair q.1 q.2 from
          Prod.ext_iff.mpr (Nat.pair_eq_pair.mp this)
        rcases lt_trichotomy (Nat.pair p.1 p.2) (Nat.pair q.1 q.2) with hlt | he | hgt
        · have : (Nat.pair p.1 p.2 : ℝ) + 1 ≤ Nat.pair q.1 q.2 := by exact_mod_cast hlt
          linarith [h.1]
        · exact he
        · have : (Nat.pair q.1 q.2 : ℝ) + 1 ≤ Nat.pair p.1 p.2 := by exact_mod_cast hgt
          linarith [h.2]
  let l (v : Fin n) (j : Fin d) := pos (v.val, j.val)
  have covers (u v : Fin n) (he : (u.val, v.val) ∈ E) : ∃ j j', Near (l u j) (l v j') := by
    obtain ⟨r, hr, s, hs, hu, hv, hm⟩ := hcov _ he
    refine ⟨⟨r.1.2, (hrow _ hr).1⟩, ⟨s.1.2, (hrow _ hs).1⟩, ?_⟩
    change r.1.1 = u.val at hu
    change s.1.1 = v.val at hv
    dsimp only [l]
    rw [← hu, ← hv]
    exact ⟨(cmp r hr s hs).mpr hm.1, (cmp s hs r hr).mpr hm.2⟩
  refine ⟨l, ?_, ?_⟩
  · intro v j j' hj
    by_contra hd
    have hn := (meet_iff _ _).mp (Set.not_disjoint_iff_nonempty_inter.mp hd)
    rcases allowed (v.val, j.val) (v.val, j'.val) hn with h | h | h
    · exact hj (Fin.ext (congrArg Prod.snd h))
    · exact (hw.2 _ h).2.2.1 rfl
    · exact (hw.2 _ h).2.2.1 rfl
  · intro u v huv
    rw [unions_iff]
    constructor
    · rintro ⟨-, he | he⟩
      · exact covers u v he
      · obtain ⟨j, j', h⟩ := covers v u he
        exact ⟨j', j, h.symm⟩
    · rintro ⟨j, j', hn⟩
      exact ⟨huv, (allowed (u.val, j.val) (v.val, j'.val) hn).resolve_left
        fun h => huv (Fin.ext (congrArg Prod.fst h))⟩

/-! ### Checking decoded fields on the raw bits -/

-- Use the vertices themselves as colors, reusing the edge payload as the coloring witness.
open GraphColoring.Verification in
private theorem graphCheck_iff {N B : Bits} {n : ℕ} {E : List (ℕ × ℕ)}
    (hn : bitDecode N = some n) (he : bitDecode B = some E) :
    gcCheck (delimit N ++ (delimit B ++ N)) B = true ↔ WellFormed (n, E) := by
  have hd : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit N ++ (delimit B ++ N)) = some (n, E, n) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, hn, he, Option.map_some]
  rw [gcCheck, hd, he]
  change ok n n E E = true ↔ _
  refine ⟨fun h => (GraphColoring.Verification.sound h).1, fun hw => ?_⟩
  have hr := recs_map E id
  rw [List.map_id] at hr
  simp only [ok, hr, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
    List.all_eq_true, List.forall_mem_map, single_iff, allPairs_iff, List.pairwise_map]
  refine ⟨⟨⟨trivial, em _⟩, fun e he' => ?_⟩, hw.1.imp_of_mem ?_⟩
  · obtain ⟨h₁, h₂, h₃, -⟩ := hw.2 _ he'
    exact ⟨h₁, h₂, h₁, h₂, h₃, h₃⟩
  · intro e f he' hf hne
    rw [pairOk_iff]
    refine ⟨fun h => hne (Prod.ext h.1 h.2), fun h => ?_, id, id, id, id⟩
    exact (hw.2 _ hf).2.2.2 (show (f.2, f.1) ∈ E from (Prod.ext h.1 h.2 : e = (f.2, f.1)) ▸ he')

private def readFields {α : Type} (read : Bits → α) (x : Bits) : α × α :=
  (read (firstFrame x), read (afterFrame x))

private def getRow : Bits → IntervalRow := readFields (readFields decodeNat)

private theorem getPair_eq {x : Bits} {p : ℕ × ℕ} (h : bitDecode x = some p) :
    readFields decodeNat x = p :=
  Prod.ext (Option.some.inj (decode_pair_fields h).1) (Option.some.inj (decode_pair_fields h).2)

private theorem getRow_eq {x : Bits} {r : IntervalRow} (h : bitDecode x = some r) : getRow x = r :=
  Prod.ext (getPair_eq (decode_pair_fields h).1) (getPair_eq (decode_pair_fields h).2)

private def overlaps (r s : IntervalRow) : Bool :=
  !decide (s.2.2 < r.2.1) && !decide (r.2.2 < s.2.1)

private def endpoints (e : ℕ × ℕ) (r s : IntervalRow) : Bool :=
  decide (r.1.1 = e.1) && decide (s.1.1 = e.2)

private def linkedRaw (c e : Bits) : Bool :=
  let r := getRow (firstFrame c)
  let s := getRow (afterFrame c)
  endpoints (readFields decodeNat e) r s || endpoints (readFields decodeNat e) s r

private def compatible (c y : Bits) : Bool :=
  let x := afterFrame c
  let r := getRow x
  let s := getRow y
  let same := decide (r.1.1 = s.1.1) && decide (r.1.2 = s.1.2)
  (!same || decide (r.2.1 = s.2.1)) &&
    (!overlaps r s || (same || anyF linkedRaw (delimit x ++ y) (firstFrame c)))

private def checkRow (d : ℕ) (c x : Bits) : Bool :=
  let r := getRow x
  decide (r.1.2 < d) && decide (r.2.1 + decodeNat c = r.2.2)

private def checkAgainst (c x : Bits) : Bool :=
  allF compatible (delimit (firstFrame c) ++ x) (afterFrame c)

private def hits (c y : Bits) : Bool :=
  let r := getRow (afterFrame c)
  endpoints (readFields decodeNat (firstFrame c)) r (getRow y) && overlaps r (getRow y)

private def findSecond (c x : Bits) : Bool :=
  anyF hits (delimit (firstFrame c) ++ x) (afterFrame c)

private def covered (R e : Bits) : Bool := anyF findSecond (delimit e ++ R) R

private def check (d : ℕ) (N E K R : Bits) : Bool :=
  GraphColoring.Verification.gcCheck (delimit N ++ (delimit E ++ N)) E &&
    (decide (0 < decodeNat K) && (allF (checkRow d) K R &&
      (allF checkAgainst (delimit E ++ R) R && allF covered R E)))

private def verify (d : ℕ) (q : Bits × Bits) : Bool :=
  (bitDecode (α := UnitMultipleIntervalRecognitionInstance) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome &&
    check d (firstFrame q.1) (afterFrame q.1) (firstFrame q.2) (afterFrame q.2)

private theorem all_spec {α : Type} [BitstringEncoding α] {x c : Bits} {as : List α}
    {P : Bits → Bits → Bool} {Q : α → Prop} (hx : bitDecode x = some as)
    (h : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    allF P c x = true ↔ ∀ a ∈ as, Q a := by
  classical
  rw [allF_decode (Q := fun a => decide (Q a)) hx (fun b a hb =>
    Bool.eq_iff_iff.mpr ((h b a hb).trans decide_eq_true_iff.symm))]
  simp [List.all_eq_true]

private theorem any_spec {α : Type} [BitstringEncoding α] {x c : Bits} {as : List α}
    {P : Bits → Bits → Bool} {Q : α → Prop} (hx : bitDecode x = some as)
    (h : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    anyF P c x = true ↔ ∃ a ∈ as, Q a := by
  classical
  rw [anyF_decode (Q := fun a => decide (Q a)) hx (fun b a hb =>
    Bool.eq_iff_iff.mpr ((h b a hb).trans decide_eq_true_iff.symm))]
  simp [List.any_eq_true]

private theorem linked_iff {B x y : Bits} {E : List (ℕ × ℕ)} {r s : IntervalRow}
    (hb : bitDecode B = some E) (hx : bitDecode x = some r) (hy : bitDecode y = some s) :
    anyF linkedRaw (delimit x ++ y) B = true ↔ Linked E r.1 s.1 := by
  have h : Linked E r.1 s.1 ↔
      ∃ e ∈ E, (r.1.1, s.1.1) = e ∨ (s.1.1, r.1.1) = e := by
    simp [Linked, and_or_left, exists_or]
  rw [h]
  apply any_spec hb
  intro b e he
  simp [linkedRaw, getRow_eq hx, getRow_eq hy, getPair_eq he, endpoints, Prod.ext_iff]

private theorem overlaps_iff (r s : IntervalRow) : overlaps r s = true ↔ Meet r s := by
  simp [overlaps, Meet]

private theorem verify_iff {x w : Bits} {n k : ℕ} {E : List (ℕ × ℕ)} {R : List IntervalRow} (d : ℕ)
    (hx : bitDecode x = some (n, E)) (hw : bitDecode w = some (k, R)) :
    verify d (x, w) = true ↔ WellFormed (n, E) ∧ Valid d E k R := by
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  obtain ⟨hk, hr⟩ := decode_pair_fields hw
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, check, Bool.and_eq_true,
    graphCheck_iff hn he, Option.some.inj hk, decide_eq_true_eq, Valid]
  apply and_congr_right
  intro _
  apply and_congr Iff.rfl
  refine and_congr (all_spec hr ?_) (and_congr (all_spec hr ?_) (all_spec he ?_))
  · intro b r hb
    simp [checkRow, getRow_eq hb, Option.some.inj hk]
  · intro b r hb
    simp only [checkAgainst, firstFrame_delimit, afterFrame_delimit]
    apply all_spec hr
    intro t s ht
    simp only [compatible, firstFrame_delimit, afterFrame_delimit, getRow_eq hb, getRow_eq ht,
      Bool.and_eq_true, Bool.or_eq_true, linked_iff he hb ht, decide_eq_true_eq,
      Bool.not_eq_true', ← Bool.not_eq_true, overlaps_iff, Prod.ext_iff]
    tauto
  · intro b e hb
    unfold covered
    apply any_spec hr
    intro t r ht
    simp only [findSecond, firstFrame_delimit, afterFrame_delimit]
    apply any_spec hr
    intro u s hu
    simp [hits, getRow_eq ht, getRow_eq hu, getPair_eq hb, endpoints, overlaps_iff, and_assoc]

/-! ### Polynomial time for arbitrary bit strings -/

private theorem polyEndpoints {e x y : Bits → Bits} (he : IsPolyTime e) (hx : IsPolyTime x)
    (hy : IsPolyTime y) :
    IsPolyTime fun s => endpoints (readFields decodeNat (e s)) (getRow (x s)) (getRow (y s)) := by
  have F := polyFirstFrame
  exact combine Bool.and (polyNatEq ((hx.comp F).comp F) (he.comp F))
    (polyNatEq ((hy.comp F).comp F) (he.comp polyAfterFrame))

private theorem polyOverlaps {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun s => overlaps (getRow (x s)) (getRow (y s)) := by
  have A := polyAfterFrame
  have F := polyFirstFrame
  exact combine Bool.and (polyNotB (polyNatLt ((hy.comp A).comp A) ((hx.comp A).comp F)))
    (polyNotB (polyNatLt ((hx.comp A).comp A) ((hy.comp A).comp F)))

private theorem polyCheck (d : ℕ) {N E K R : Bits → Bits}
    (hn : IsPolyTime N) (he : IsPolyTime E) (hk : IsPolyTime K) (hr : IsPolyTime R) :
    IsPolyTime fun s => check d (N s) (E s) (K s) (R s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hgraph :=
    (StreamScan.polyPair (polyPack hn (polyPack he hn)) he).comp
      GraphColoring.Verification.isPolyTime_gcCheck
  have hd : IsPolyTime fun s => decide ((getRow (afterFrame s)).1.2 < d) := by
    have h := polyNatLt ((A.comp F).comp A) (polyConst (bitEncode d))
    have heq : decodeNat (bitEncode d) = d := Option.some.inj (bitDecode_bitEncode d)
    convert h using 1
    funext s
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, heq]
    rfl
  have hrow : IsPolyTime fun s => checkRow d (firstFrame s) (afterFrame s) :=
    combine Bool.and hd (MaximumWeightConnectedSubgraph.polyNatAdd ((A.comp A).comp F) F
      ((A.comp A).comp A))
  have hlink : IsPolyTime fun s => linkedRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyEndpoints A (F.comp F) (F.comp A)) (polyEndpoints A (F.comp A) (F.comp F))
  have hx := F.comp A
  have hsame := combine Bool.and (polyNatEq ((hx.comp F).comp F) ((A.comp F).comp F))
    (polyNatEq ((hx.comp F).comp A) ((A.comp F).comp A))
  have hcomp : IsPolyTime fun s => compatible (firstFrame s) (afterFrame s) :=
    combine Bool.and
      (combine Bool.or (polyNotB hsame) (polyNatEq ((hx.comp A).comp F) ((A.comp A).comp F)))
      (combine Bool.or (polyNotB (polyOverlaps hx A))
        (combine Bool.or hsame (polyAnyF hlink (polyPack hx A) (F.comp F))))
  have hagainst : IsPolyTime fun s => checkAgainst (firstFrame s) (afterFrame s) :=
    polyAllF hcomp (polyPack (F.comp F) A) hx
  have hhit : IsPolyTime fun s => hits (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyEndpoints (F.comp F) hx A) (polyOverlaps hx A)
  have hsecond : IsPolyTime fun s => findSecond (firstFrame s) (afterFrame s) :=
    polyAnyF hhit (polyPack (F.comp F) A) hx
  have hcover : IsPolyTime fun s => covered (firstFrame s) (afterFrame s) :=
    polyAnyF hsecond (polyPack A F) F
  exact combine Bool.and hgraph (combine Bool.and (polyNatLt (polyConst []) hk)
    (combine Bool.and (polyAllF hrow hk hr) (combine Bool.and
      (polyAllF hagainst (polyPack he hr) hr) (polyAllF hcover hr he))))

private theorem isPolyTime_intervalVerifier (d : ℕ) : IsPolyTime (verify d) := by
  have unframe : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp unframe
  have hw := polyAfterFrame.comp unframe
  have hp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hi : PolyDecodable UnitMultipleIntervalRecognitionInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_list hp)
  have hc : PolyDecodable Cert :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_prod hp hp))
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw))
    (polyCheck d (hx.comp polyFirstFrame) (hx.comp polyAfterFrame) (hw.comp polyFirstFrame)
      (hw.comp polyAfterFrame))
  refine polyFromRaw h ?_
  rintro ⟨x, w⟩
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### A polynomial bound even with a binary vertex count -/

open Polynomial (C X)

private noncomputable def budget (d : ℕ) : Polynomial ℕ :=
  let m := 4 * (X + 1) + 2 * C d + 3 * (4 * X + 1) ^ 2 + 4
  2 * (4 * X + 1) + 1 + 2 * X * (2 * m + 1)

private theorem short {x : Bits} {n d k : ℕ} {E : List (ℕ × ℕ)} {R : List IntervalRow}
    (hx : bitDecode x = some (n, E)) (hv : Valid d E k R) (hl : R.length = 2 * E.length)
    (hk : k ≤ 4 * E.length + 1)
    (hr : ∀ r ∈ R, r.1.1 < n ∧ r.2.2 ≤ (4 * E.length + 1) ^ 2) :
    (bitEncode (k, R)).length ≤ (budget d).eval x.length := by
  have he : E.length ≤ x.length := decoded_snd_list_length_le hx
  have hn : n.size ≤ x.length + 1 := by
    have h := MaximumWeightConnectedSubgraph.size_decodeNat_le (firstFrame x)
    rw [Option.some.inj (decode_pair_fields hx).1] at h
    have := length_frames x
    omega
  let m := 4 * (x.length + 1) + 2 * d + 3 * (4 * x.length + 1) ^ 2 + 4
  have hs (a : ℕ) : a.size ≤ a := Nat.size_le.mpr Nat.lt_two_pow_self
  have hrow (r : IntervalRow) (h : r ∈ R) : (bitEncode r).length ≤ m := by
    have h₁ := (Nat.size_le_size (hr _ h).1.le).trans hn
    obtain ⟨hj, hadd⟩ := hv.2.1 r h
    have h₂ := (hs r.1.2).trans hj.le
    have h₃ := (hr _ h).2.trans (Nat.pow_le_pow_left
      (show 4 * E.length + 1 ≤ 4 * x.length + 1 by omega) 2)
    change (delimit (bitEncode r.1) ++ bitEncode r.2).length ≤ m
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length, m]
    have := hs r.2.1
    have := hs r.2.2
    omega
  have hlist := (MaximumWeightConnectedSubgraph.length_encode_list_le m R hrow).trans
    (Nat.mul_le_mul_right _ (show R.length ≤ 2 * x.length by omega))
  change (delimit (bitEncode k) ++ bitEncode R).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode, budget,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
  exact Nat.add_le_add (by have := hs k; omega) hlist

private theorem membership (d : ℕ) :
    unitMultipleIntervalRecognitionDec d ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨budget d, verify d, isPolyTime_intervalVerifier d, fun x => ?_⟩
  cases hx : bitDecode (α := UnitMultipleIntervalRecognitionInstance) x with
  | none => simp [unitMultipleIntervalRecognitionDec, hx, verify]
  | some i =>
    obtain ⟨n, E⟩ := i
    simp only [unitMultipleIntervalRecognitionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨k, R, hv, hl, hk, hr⟩ := complete hw hf
      exact ⟨bitEncode (k, R), short hx hv hl hk hr,
        (verify_iff d hx (bitDecode_bitEncode (k, R))).mpr ⟨hw, hv⟩⟩
    · rintro ⟨w, -, hw⟩
      cases h : bitDecode (α := Cert) w with
      | none => simp [verify, h] at hw
      | some c =>
        obtain ⟨k, R⟩ := c
        obtain ⟨hf, hv⟩ := (verify_iff d hx h).mp hw
        exact ⟨hf, sound hf hv⟩

-- The lower bound belongs to the recognition statement; membership works for every fixed d.
/-- **UNIT d-INTERVAL GRAPH RECOGNITION belongs to NP for every fixed `d ≥ 2`.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem unitMultipleIntervalRecognition_mem_NP (d : ℕ) (_hd : 2 ≤ d) :
    unitMultipleIntervalRecognitionDec d ∈ Cslib.Complexity.NP := membership d

end MetaMathlibExt.Complexity.NPComplete.UnitMultipleIntervalRecognition
