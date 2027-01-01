/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitMultipleIntervalRecognitionDefs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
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

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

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

/-! ### Checking the decoded graph and sparse certificate -/

private def verify (d : ℕ) (z : UnitMultipleIntervalRecognitionInstance × Cert) : Bool :=
  let n := z.1.1
  let E := z.1.2
  decide (E.Nodup ∧ ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E) &&
    @decide (Valid d E z.2.1 z.2.2) (by unfold Valid Meet Linked; infer_instance)

private theorem verify_iff (d : ℕ) (i : UnitMultipleIntervalRecognitionInstance) (c : Cert) :
    verify d (i, c) = true ↔ WellFormed i ∧ Valid d i.2 c.1 c.2 := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq]
  rfl

attribute [local fun_prop] PolyRaw.le

private theorem polyVerify (d : ℕ) : PolyRaw (verify d) := by
  unfold verify Valid Meet Linked
  simp only [↓List.decide_forall_mem, ↓List.decide_exists_mem, ↓Bool.decide_and, ↓Bool.decide_or,
    ← List.dedup_eq_self, ne_eq, imp_iff_not_or, decide_not]
  fun_prop

/-! ### A polynomial bound even with a binary vertex count -/

open Polynomial (C X)
open Cslib.Complexity.PolyTimeKit

private noncomputable def budget (d : ℕ) : Polynomial ℕ :=
  let m := 2 * X + 2 * C d + 3 * (4 * X + 1) ^ 2 + 4
  2 * (4 * X + 1) + 1 + 2 * X * (2 * m + 1)

private theorem short {n d k : ℕ} {E : List (ℕ × ℕ)} {R : List IntervalRow}
    (hv : Valid d E k R) (hl : R.length = 2 * E.length) (hk : k ≤ 4 * E.length + 1)
    (hr : ∀ r ∈ R, r.1.1 < n ∧ r.2.2 ≤ (4 * E.length + 1) ^ 2) :
    (bitEncode (k, R)).length ≤ (budget d).eval (bitEncode (n, E)).length := by
  let N := (bitEncode (n, E)).length
  have hN : N = 2 * n.size + 1 + (bitEncode E).length := by
    simp only [N, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  have he : E.length ≤ N := by have := PolyRaw.length_le_encode_list E; omega
  let m := 2 * N + 2 * d + 3 * (4 * N + 1) ^ 2 + 4
  have hrow (r : IntervalRow) (h : r ∈ R) : (bitEncode r).length ≤ m := by
    have h₁ := Nat.size_le_size (hr _ h).1.le
    obtain ⟨hj, hadd⟩ := hv.2.1 r h
    have h₂ := (size_le_self r.1.2).trans hj.le
    have h₃ := (hr _ h).2.trans (Nat.pow_le_pow_left
      (show 4 * E.length + 1 ≤ 4 * N + 1 by omega) 2)
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode, m]
    have := size_le_self r.2.1
    have := size_le_self r.2.2
    omega
  have hlist := (length_bitEncode_list_le hrow).trans
    (Nat.mul_le_mul_right _ (show R.length ≤ 2 * N by omega))
  rw [length_bitEncode_prod (k, R)]
  simp only [BinaryNatEncoding.length_bitEncode, budget, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_one]
  exact Nat.add_le_add (by have := size_le_self k; omega) hlist

private theorem membership (d : ℕ) :
    unitMultipleIntervalRecognitionDec d ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hd := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ UnitMultipleIntervalRecognitionFeasible d i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list hc))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list hd))
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_prod hc hc)))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_prod hd hd)))
    ?_ (polyVerify d) ?_ (budget d) ?_
  · intro x
    cases hx : bitDecode (α := UnitMultipleIntervalRecognitionInstance) x <;>
      simp [unitMultipleIntervalRecognitionDec, hx]
  · intro i c h
    obtain ⟨hw, hv⟩ := (verify_iff d i c).mp h
    exact ⟨hw, sound hw hv⟩
  · rintro i ⟨hw, hf⟩
    obtain ⟨k, R, hv, hl, hk, hr⟩ := complete hw hf
    exact ⟨(k, R), (verify_iff d i (k, R)).mpr ⟨hw, hv⟩, short hv hl hk hr⟩

/-- **UNIT d-INTERVAL GRAPH RECOGNITION belongs to NP for every fixed `d : ℕ`.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time (extending NP membership to
arbitrary `d : ℕ`, not only `d ≥ 2`, is derived here). -/
public theorem unitMultipleIntervalRecognition_mem_NP (d : ℕ) :
    unitMultipleIntervalRecognitionDec d ∈ Cslib.Complexity.NP := membership d

end MetaMathlibExt.Complexity.NPComplete.UnitMultipleIntervalRecognition
