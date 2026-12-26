/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FixedColumnHooks
import Mathlib.Data.List.Sort
import Mathlib.Data.Finset.Sym
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.Ring


/-!
# Fixed column hooks of prescribed length in odd partitions

The hook equations determine the row. Splitting the odd parts above and below that row gives
finite symmetric powers and multiplicities of smaller odd parts. Their weighted sums yield
Gaussian binomials and finite approximations to the inverse Pochhammer factors.

Source: Philip Cuthbertson, *Fixed Hooks in Arbitrary Columns of Partitions*, INTEGERS 25
(2025), Article A28, Theorem 12 (`integers-2025-A28-thm-12`).
-/

namespace MetaMathlibExt

open Finset PowerSeries MathlibExt

private theorem qualifying_row_iff (n m k d : ℕ) (h : ℤ) (hm : 1 ≤ m)
    (hd : (d : ℤ) = k - h - 1) (p : n.Partition) :
    ((Finset.Icc 1 n).filter (fun s =>
      IsFixedColumnHook p m s h ∧ partitionHookLength p s m = k)).Nonempty ↔
      d + 1 ≤ n ∧ m ≤ partitionRowLen p (d + 1) ∧
        partitionHookLength p (d + 1) m = k := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨hsn, ⟨hs, _, hms, he⟩, hek⟩ := Finset.mem_filter.mp hs
    have es : s = d + 1 := by omega
    subst s
    exact ⟨(Finset.mem_Icc.mp hsn).2, hms, hek⟩
  · rintro ⟨hn, hms, hek⟩
    refine ⟨d + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hn⟩,
      ⟨by omega, hm, hms, ?_⟩, hek⟩⟩
    omega

private theorem sorted_filter_length (l : List ℕ) (hl : l.Pairwise (· ≥ ·))
    (s j : ℕ) (hs : 1 ≤ s) (hlen : s ≤ l.length) :
    s ≤ (l.filter (fun x => decide (j ≤ x))).length ↔
      j ≤ l[s - 1]'(by omega) := by
  induction l generalizing s with
  | nil => simp only [List.length_nil] at hlen; omega
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp hl
    by_cases hj : j ≤ a
    · cases s with
      | zero => omega
      | succ s =>
        cases s with
        | zero => simp [hj]
        | succ s =>
          simpa [hj] using ih hl (s + 1) (by omega) (by simpa using hlen)
    · have he : l.filter (fun x => decide (j ≤ x)) = [] :=
        List.filter_eq_nil_iff.mpr fun x hx hxj =>
          hj ((of_decide_eq_true hxj).trans (ha x hx))
      have hn : ¬ j ≤ (a :: l)[s - 1]'(by omega) := by
        intro hjx
        exact hj (hjx.trans (by
          cases s with
          | zero => omega
          | succ s =>
            cases s with
            | zero => simp
            | succ s =>
              exact ha _ (List.getElem_mem (by simp only [List.length_cons] at hlen; omega))))
      simp [hj, he, hn, Nat.ne_of_gt hs]

private theorem row_eq_sorted (n s : ℕ) (p : n.Partition) (hs : 1 ≤ s)
    (hlen : s ≤ p.parts.card) :
    partitionRowLen p s =
      (p.parts.sort (· ≥ ·))[s - 1]'(by simpa using (by omega : s - 1 < p.parts.card)) := by
  let l := p.parts.sort (· ≥ ·)
  have hl : (↑l : Multiset ℕ) = p.parts := Multiset.sort_eq ..
  have hls : l.Pairwise (· ≥ ·) := Multiset.pairwise_sort p.parts (· ≥ ·)
  have hslen : s ≤ l.length := by simpa [← hl] using hlen
  have ha : l[s - 1]'(by omega) ≤ n :=
    Nat.Partition.le_of_mem_parts (p := p) (by rw [← hl]; exact List.getElem_mem _)
  have he : ((Finset.Icc 1 n).filter (fun j => s ≤ partitionColLen p j)) =
      Finset.Icc 1 (l[s - 1]'(by omega)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    rw [partitionColLen, ← hl, Multiset.filter_coe, Multiset.coe_card,
      sorted_filter_length l hls s j hs hslen]
    omega
  rw [partitionRowLen, he, Nat.card_Icc]
  dsimp [l]

private theorem row_card_bound (n s : ℕ) (p : n.Partition)
    (hrow : 1 ≤ partitionRowLen p s) : s ≤ p.parts.card := by
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hrow
  have hjs := (Finset.mem_filter.mp hj).2
  exact hjs.trans (Multiset.card_le_card (Multiset.filter_le _ _))

private theorem qualifying_parameters (n m k d : ℕ) (h : ℤ) (hm : 1 ≤ m)
    (hd : (d : ℤ) = k - h - 1) (p : n.Partition) (hp : p ∈ Nat.Partition.odds n)
    (hq : ((Finset.Icc 1 n).filter (fun s =>
      IsFixedColumnHook p m s h ∧ partitionHookLength p s m = k)).Nonempty) :
    ∃ l ∈ Finset.Icc 1 k, (Odd m → Odd l) ∧ (Even m → Even l) ∧
      partitionRowLen p (d + 1) = m + l - 1 ∧
      partitionColLen p m = d + 1 + (k - l) := by
  obtain ⟨hn, hmr, hk⟩ := (qualifying_row_iff n m k d h hm hd p).mp hq
  have hlen := row_card_bound n (d + 1) p (hm.trans hmr)
  have hr := row_eq_sorted n (d + 1) p (by omega) hlen
  let a := partitionRowLen p (d + 1)
  have ha : a ∈ p.parts := by
    change partitionRowLen p (d + 1) ∈ p.parts
    rw [hr, ← Multiset.mem_sort (r := (· ≥ ·))]
    exact List.getElem_mem _
  have hoa : Odd a := by
    exact Nat.not_even_iff_odd.mp ((Finset.mem_filter.mp hp).2 a ha)
  have hcol : d + 1 ≤ partitionColLen p m := by
    rw [partitionColLen, ← Multiset.sort_eq p.parts (· ≥ ·), Multiset.filter_coe,
      Multiset.coe_card]
    exact (sorted_filter_length _ (Multiset.pairwise_sort _ _) (d + 1) m
      (by omega) (by simpa using hlen)).mpr (by simpa [hr] using hmr)
  let l := a - m + 1
  have hal : a = m + l - 1 := by dsimp [l, a]; omega
  have hl : l ∈ Finset.Icc 1 k := by
    apply Finset.mem_Icc.mpr
    dsimp [l, a] at *
    unfold partitionHookLength at hk
    omega
  refine ⟨l, hl, ?_, ?_, hal, ?_⟩
  · intro hom
    rw [Nat.odd_iff] at hoa hom ⊢
    omega
  · intro hem
    rw [Nat.odd_iff] at hoa
    rw [Nat.even_iff] at hem ⊢
    omega
  · unfold partitionHookLength at hk
    dsimp [a] at hal
    have hlk := (Finset.mem_Icc.mp hl).2
    omega

private theorem count_by_l (n m k d : ℕ) (h : ℤ) (hm : 1 ≤ m)
    (hd : (d : ℤ) = k - h - 1) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ l, (Odd m → Odd l) → (Even m → Even l) → P l) :
    (((Nat.Partition.odds n).filter (fun p =>
      ((Finset.Icc 1 n).filter (fun s =>
        IsFixedColumnHook p m s h ∧ partitionHookLength p s m = k)).Nonempty)).card : ℚ) =
      ∑ l ∈ (Finset.Icc 1 k).filter P,
        (((Nat.Partition.odds n).filter (fun p => d + 1 ≤ n ∧
          partitionRowLen p (d + 1) = m + l - 1 ∧
          partitionColLen p m = d + 1 + (k - l))).card : ℚ) := by
  let S := (Nat.Partition.odds n).filter (fun p =>
    ((Finset.Icc 1 n).filter (fun s =>
      IsFixedColumnHook p m s h ∧ partitionHookLength p s m = k)).Nonempty)
  let f : n.Partition → ℕ := fun p => partitionRowLen p (d + 1) - m + 1
  have hmap : Set.MapsTo f S ((Finset.Icc 1 k).filter P) := by
    intro p hp
    obtain ⟨hpo, hpq⟩ := Finset.mem_filter.mp hp
    obtain ⟨l, hl, ho, he, hr, _⟩ := qualifying_parameters n m k d h hm hd p hpo hpq
    have hel : f p = l := by dsimp [f]; have := (Finset.mem_Icc.mp hl).1; omega
    rw [hel]
    exact Finset.mem_filter.mpr ⟨hl, hP l ho he⟩
  have hc := Finset.card_eq_sum_card_fiberwise hmap
  change (S.card : ℚ) = _
  rw [hc, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro l hl
  obtain ⟨hl, _⟩ := Finset.mem_filter.mp hl
  obtain ⟨hl1, hlk⟩ := Finset.mem_Icc.mp hl
  apply congrArg (fun t : Finset n.Partition => (t.card : ℚ))
  ext p
  simp only [S, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hpo, hpq⟩, hfl⟩
    obtain ⟨hn, hmr, hk⟩ := (qualifying_row_iff n m k d h hm hd p).mp hpq
    have hr : partitionRowLen p (d + 1) = m + l - 1 := by dsimp [f] at hfl; omega
    refine ⟨hpo, hn, hr, ?_⟩
    unfold partitionHookLength at hk
    omega
  · rintro ⟨hpo, hn, hr, hc⟩
    have hmr : m ≤ partitionRowLen p (d + 1) := by omega
    have hk : partitionHookLength p (d + 1) m = k := by
      unfold partitionHookLength
      omega
    exact ⟨⟨hpo, (qualifying_row_iff n m k d h hm hd p).mpr ⟨hn, hmr, hk⟩⟩,
      by dsimp [f]; omega⟩

private theorem odd_exponent (m k d l : ℕ) (h : ℤ) (hm : 1 ≤ m)
    (hl : l ≤ k) (hd : (d : ℤ) = k - h - 1) :
    ((k : ℤ) + l * (k - h - 1) + (m - 1) * (2 * k - h - l)).toNat =
      (d + 1) * (m + l - 1) + (k - l) * m := by
  have he : (k : ℤ) + l * (k - h - 1) + (m - 1) * (2 * k - h - l) =
      (((d + 1) * (m + l - 1) + (k - l) * m : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ m + l), Nat.cast_sub hl]
    rw [hd]
    ring
  rw [he, Int.toNat_natCast]

private theorem even_exponent (m k d l : ℕ) (h : ℤ) (hm : 1 ≤ m)
    (hl : l ≤ k) (hd : (d : ℤ) = k - h - 1) :
    ((k : ℤ) + l * (k - h - 1) + (m - 1) * (2 * k - h - l) + (k - l)).toNat =
      (d + 1) * (m + l - 1) + (k - l) * (m + 1) := by
  have he : (k : ℤ) + l * (k - h - 1) + (m - 1) * (2 * k - h - l) + (k - l) =
      (((d + 1) * (m + l - 1) + (k - l) * (m + 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ m + l), Nat.cast_sub hl]
    rw [hd]
    ring
  rw [he, Int.toNat_natCast]

private theorem sym_range_split (r w : ℕ) :
    (range (w + 2)).sym (r + 1) =
      ((range (w + 2)).sym r).image (Sym.cons 0) ∪
        ((range (w + 1)).sym (r + 1)).image (Sym.map (· + 1)) := by
  ext s
  constructor
  · intro hs
    have hb := mem_sym_iff.mp hs
    by_cases h0 : 0 ∈ s
    · obtain ⟨t, rfl⟩ := Sym.exists_cons_of_mem h0
      exact mem_union_left _ (mem_image.mpr ⟨t,
        mem_sym_iff.mpr (fun a ha => hb a (Sym.mem_cons_of_mem ha)), rfl⟩)
    · let t := s.map (· - 1)
      have ht : t ∈ (range (w + 1)).sym (r + 1) := by
        apply mem_sym_iff.mpr
        intro a ha
        obtain ⟨b, hb', rfl⟩ := Sym.mem_map.mp ha
        have hbw := mem_range.mp (hb b hb')
        have hb0 : b ≠ 0 := fun e => h0 (e ▸ hb')
        apply mem_range.mpr
        omega
      have he : t.map (· + 1) = s := by
        rw [Sym.map_map]
        apply (Sym.map_congr (g := id) rfl ?_).trans (Sym.map_id _)
        intro a ha
        have ha0 : a ≠ 0 := fun e => h0 (e ▸ ha)
        dsimp [Function.comp_def]
        omega
      exact mem_union_right _ (mem_image.mpr ⟨t, ht, he⟩)
  · intro hs
    rcases mem_union.mp hs with hs | hs
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
      apply mem_sym_iff.mpr
      intro a ha
      rcases Sym.mem_cons.mp ha with rfl | ha
      · simp
      · exact mem_sym_iff.mp ht a ha
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
      apply mem_sym_iff.mpr
      intro a ha
      obtain ⟨b, hb, rfl⟩ := Sym.mem_map.mp ha
      have := mem_range.mp (mem_sym_iff.mp ht b hb)
      apply mem_range.mpr
      omega

private theorem sym_range_split_disjoint (r w : ℕ) :
    Disjoint (((range (w + 2)).sym r).image (Sym.cons 0))
      (((range (w + 1)).sym (r + 1)).image (Sym.map (· + 1))) := by
  apply disjoint_left.mpr
  intro s hs ht
  obtain ⟨u, _, rfl⟩ := mem_image.mp hs
  obtain ⟨v, _, hv⟩ := mem_image.mp ht
  have hz : 0 ∈ v.map (· + 1) := hv ▸ Sym.mem_cons_self 0 u
  obtain ⟨a, _, ha⟩ := Sym.mem_map.mp hz
  omega

private theorem sum_sym_range (q : ℚ⟦X⟧) (r w : ℕ) :
    ∑ t ∈ (range (w + 1)).sym r, q ^ (t : Multiset ℕ).sum =
      gaussBinom q (r + w) r := by
  induction r generalizing w with
  | zero =>
    simp only [sym_zero, sum_singleton, Nat.zero_add, gaussBinom_zero_right]
    change q ^ 0 = 1
    simp
  | succ r ihr =>
    induction w with
    | zero =>
      simp only [Nat.zero_add, Nat.add_zero, range_one, sym_singleton, sum_singleton,
        Sym.coe_replicate, Multiset.sum_replicate, nsmul_zero, pow_zero, gaussBinom_self]
    | succ w ihw =>
      rw [show w + 1 + 1 = w + 2 by omega, sym_range_split,
        sum_union (sym_range_split_disjoint r w), sum_image, sum_image]
      · have hshift (t : Sym ℕ (r + 1)) :
            (t.map (· + 1) : Multiset ℕ).sum = (t : Multiset ℕ).sum + (r + 1) := by
          change (Multiset.map (fun x => x + 1) (t : Multiset ℕ)).sum = _
          rw [Multiset.sum_map_add]
          change (Multiset.map id (t : Multiset ℕ)).sum +
            (Multiset.map (Function.const ℕ 1) (t : Multiset ℕ)).sum = _
          simp [Nat.add_comm]
        simp only [Sym.coe_cons, Multiset.sum_cons, zero_add, hshift, pow_add, ← sum_mul]
        rw [ihr, ihw, show r + 1 + (w + 1) = (r + w + 1) + 1 by omega,
          gaussBinom_succ_succ]
        rw [show r + (w + 1) = r + w + 1 by omega, show r + 1 + w = r + w + 1 by omega,
          mul_comm]
        rw [← pow_add]
      · exact (Sym.map_injective (fun _ _ h => Nat.add_right_cancel h) _).injOn
      · intro a _ b _ hab
        exact (Sym.cons_inj_right 0 a b).mp hab

private def smallParts (j : ℕ) (c : Fin j → ℕ) : Multiset ℕ :=
  ∑ i : Fin j, Multiset.replicate (c i) (2 * (i : ℕ) + 1)

private theorem mem_smallParts (j : ℕ) (c : Fin j → ℕ) (x : ℕ)
    (hx : x ∈ smallParts j c) : 0 < x ∧ Odd x ∧ x < 2 * j := by
  obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp hx
  have hi' := Multiset.eq_of_mem_replicate hi
  have := i.isLt
  subst x
  constructor
  · omega
  constructor
  · rw [Nat.odd_iff]
    omega
  · omega

private theorem count_smallParts (j : ℕ) (c : Fin j → ℕ) (i : Fin j) :
    (smallParts j c).count (2 * (i : ℕ) + 1) = c i := by
  have hinj : Function.Injective (fun i : Fin j => 2 * (i : ℕ) + 1) := by
    intro i i' he
    apply Fin.ext
    change 2 * (i : ℕ) + 1 = 2 * (i' : ℕ) + 1 at he
    omega
  simp only [smallParts, Multiset.count_sum', Multiset.count_replicate, hinj.eq_iff]
  simp

private theorem sum_smallParts (j : ℕ) (c : Fin j → ℕ) :
    (smallParts j c).sum = ∑ i : Fin j, (2 * (i : ℕ) + 1) * c i := by
  simp [smallParts, Multiset.sum_sum, Multiset.sum_replicate, mul_comm]

private abbrev HookShape (d t j : ℕ) := Sym ℕ d × Sym ℕ t × (Fin j → ℕ)

private def hookShapes (n d t j w : ℕ) : Finset (HookShape d t j) :=
  (Finset.range (n + 1)).sym d ×ˢ
    ((Finset.range (w + 1)).sym t ×ˢ Fintype.piFinset (fun _ : Fin j => Finset.range (n + 1)))

private def hookParts (d t j a b : ℕ) (z : HookShape d t j) : Multiset ℕ :=
  (z.1 : Multiset ℕ).map (fun x => 2 * x + a) + {a} +
    (z.2.1 : Multiset ℕ).map (fun x => 2 * x + b) + smallParts j z.2.2

private theorem hookParts_sum (d t j a b : ℕ) (z : HookShape d t j) :
    (hookParts d t j a b z).sum =
      (d + 1) * a + t * b + 2 * (z.1 : Multiset ℕ).sum +
        2 * (z.2.1 : Multiset ℕ).sum + ∑ i : Fin j, (2 * (i : ℕ) + 1) * z.2.2 i := by
  have hu (z : Multiset ℕ) (a : ℕ) :
      (z.map (fun x => 2 * x + a)).sum = 2 * z.sum + z.card * a := by
    rw [Multiset.sum_map_add]
    change (z.map (fun x => 2 * id x)).sum + (z.map (Function.const ℕ a)).sum = _
    rw [Multiset.sum_map_mul_left, Multiset.map_id, Multiset.map_const,
      Multiset.sum_replicate, nsmul_eq_mul]
    rfl
  simp only [hookParts, Multiset.sum_add, Multiset.sum_singleton, hu, Sym.card_coe,
    sum_smallParts]
  ring

private theorem hookParts_pos_odd (d t j w a b : ℕ)
    (hb : b = 2 * j + 1) (ha : a = b + 2 * w) (z : HookShape d t j) :
    ∀ x ∈ hookParts d t j a b z, 0 < x ∧ Odd x := by
  intro x hx
  rcases Multiset.mem_add.mp hx with hx | hx
  · rcases Multiset.mem_add.mp hx with hx | hx
    · rcases Multiset.mem_add.mp hx with hx | hx
      · obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx
        constructor
        · omega
        · rw [Nat.odd_iff]
          omega
      · rw [Multiset.mem_singleton.mp hx]
        constructor
        · omega
        · rw [Nat.odd_iff]
          omega
    · obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx
      constructor
      · omega
      · rw [Nat.odd_iff]
        omega
  · exact ⟨(mem_smallParts j z.2.2 x hx).1,
      (mem_smallParts j z.2.2 x hx).2.1⟩

private theorem hookParts_row_col (n m d t j w a b : ℕ)
    (hb : b = 2 * j + 1) (ha : a = b + 2 * w) (hjm : 2 * j ≤ m) (hmb : m ≤ b)
    (z : HookShape d t j) (hz : z ∈ hookShapes n d t j w)
    (p : n.Partition) (hp : p.parts = hookParts d t j a b z) :
    partitionRowLen p (d + 1) = a ∧ partitionColLen p m = d + 1 + t := by
  simp only [hookShapes, Finset.mem_product] at hz
  obtain ⟨hu, hv, _⟩ := hz
  let U := (z.1 : Multiset ℕ).map (fun x => 2 * x + a)
  let V := (z.2.1 : Multiset ℕ).map (fun x => 2 * x + b)
  let C := smallParts j z.2.2
  have hU (x : ℕ) (hx : x ∈ U) : a ≤ x := by
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
    omega
  have hV (x : ℕ) (hx : x ∈ V) : b ≤ x ∧ x ≤ a := by
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hx
    have hiw := Finset.mem_range.mp (Finset.mem_sym_iff.mp hv i hi)
    omega
  have hC (x : ℕ) (hx : x ∈ C) : x < m := by
    have h := (mem_smallParts j z.2.2 x hx).2.2
    omega
  have ha1 : 1 ≤ a := by omega
  have hma : m ≤ a := by omega
  have hparts : p.parts = U + {a} + V + C := hp
  have han : a ≤ n := Nat.Partition.le_of_mem_parts (p := p) (by simp [hparts])
  have hcol : partitionColLen p m = d + 1 + t := by
    unfold partitionColLen
    rw [hparts]
    simp only [Multiset.filter_add, Multiset.filter_singleton, ite_eq_left hma]
    rw [Multiset.filter_eq_self.mpr (fun x hx => hma.trans (hU x hx)),
      Multiset.filter_eq_self.mpr (fun x hx => hmb.trans (hV x hx).1),
      Multiset.filter_eq_nil.mpr (fun x hx => (hC x hx).not_ge)]
    simp [U, V, Nat.add_assoc]
  have hrows : ((Finset.Icc 1 n).filter (fun q => d + 1 ≤ partitionColLen p q)) =
      Finset.Icc 1 a := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc]
    unfold partitionColLen
    rw [hparts, Multiset.filter_add, Multiset.filter_add, Multiset.filter_add]
    by_cases hq : q ≤ a
    · rw [Multiset.filter_eq_self.mpr (fun x hx => hq.trans (hU x hx))]
      simp only [Multiset.filter_singleton, ite_eq_left hq, Multiset.card_add,
        Multiset.card_singleton]
      have huCard : U.card = d := by simp [U]
      rw [huCard]
      omega
    · have hVq : V.filter (q ≤ ·) = 0 :=
        Multiset.filter_eq_nil.mpr (fun x hx hqx => hq (hqx.trans (hV x hx).2))
      have hCq : C.filter (q ≤ ·) = 0 :=
        Multiset.filter_eq_nil.mpr (fun x hx hqx => hq (hqx.trans ((hC x hx).le.trans hma)))
      rw [hVq, hCq]
      simp only [Multiset.filter_singleton, ite_eq_right hq, Multiset.card_add,
        show (∅ : Multiset ℕ).card = 0 from rfl, add_zero]
      have hqCard : (U.filter (q ≤ ·)).card ≤ d := by
        simpa [U] using Multiset.card_le_card (Multiset.filter_le (q ≤ ·) U)
      omega
  exact ⟨by rw [partitionRowLen, hrows, Nat.card_Icc]; omega, hcol⟩

private theorem smallParts_counts (j : ℕ) (S : Multiset ℕ)
    (hs : ∀ x ∈ S, Odd x ∧ x < 2 * j) :
    smallParts j (fun i => S.count (2 * (i : ℕ) + 1)) = S := by
  apply Multiset.ext.mpr
  intro x
  by_cases hi : ∃ i : Fin j, 2 * (i : ℕ) + 1 = x
  · obtain ⟨i, rfl⟩ := hi
    exact count_smallParts j _ i
  · have hns : x ∉ S := by
      intro hx
      obtain ⟨ho, hb⟩ := hs x hx
      obtain ⟨i, he⟩ := ho
      exact hi ⟨⟨i, by omega⟩, by dsimp; omega⟩
    have hnc : x ∉ smallParts j (fun i => S.count (2 * (i : ℕ) + 1)) := by
      intro hx
      obtain ⟨i, _, hi'⟩ := Multiset.mem_sum.mp hx
      exact hi ⟨i, (Multiset.eq_of_mem_replicate hi').symm⟩
    simp [Multiset.count_eq_zero_of_notMem hns, Multiset.count_eq_zero_of_notMem hnc]

private theorem upper_split_unique (a : ℕ) (U V U' V' : Multiset ℕ)
    (hu : ∀ x ∈ U, a ≤ x) (hv : ∀ x ∈ V, x ≤ a)
    (hu' : ∀ x ∈ U', a ≤ x) (hv' : ∀ x ∈ V', x ≤ a)
    (hc : U.card = U'.card) (he : U + V = U' + V') : U = U' ∧ V = V' := by
  have hgt : U.filter (a < ·) = U'.filter (a < ·) := by
    have h := congrArg (Multiset.filter (a < ·)) he
    simpa only [Multiset.filter_add,
      Multiset.filter_eq_nil.mpr (fun x hx => (hv x hx).not_gt),
      Multiset.filter_eq_nil.mpr (fun x hx => (hv' x hx).not_gt), Multiset.add_zero] using h
  have hneq : U.filter (· ≠ a) = U'.filter (· ≠ a) := by
    have h1 : U.filter (· ≠ a) = U.filter (a < ·) :=
      Multiset.filter_congr (fun x hx => by have := hu x hx; omega)
    have h2 : U'.filter (· ≠ a) = U'.filter (a < ·) :=
      Multiset.filter_congr (fun x hx => by have := hu' x hx; omega)
    rw [h1, h2, hgt]
  have hcount : U.count a = U'.count a := by
    have hU := congrArg Multiset.card (Multiset.filter_add_not (· = a) U)
    have hU' := congrArg Multiset.card (Multiset.filter_add_not (· = a) U')
    simp only [Multiset.card_add, Multiset.filter_eq', Multiset.card_replicate] at hU hU'
    change U.count a + (U.filter (· ≠ a)).card = U.card at hU
    change U'.count a + (U'.filter (· ≠ a)).card = U'.card at hU'
    rw [hneq] at hU
    omega
  have hUU : U = U' := by
    rw [← Multiset.filter_add_not (· = a) U, ← Multiset.filter_add_not (· = a) U',
      Multiset.filter_eq', Multiset.filter_eq', hcount, hneq]
  exact ⟨hUU, by simpa [hUU] using he⟩

private theorem hookParts_small (d t j w m a b : ℕ) (hb : b = 2 * j + 1)
    (ha : a = b + 2 * w) (hjm : 2 * j ≤ m) (hmb : m ≤ b) (z : HookShape d t j) :
    (hookParts d t j a b z).filter (· < m) = smallParts j z.2.2 := by
  have hau : ((z.1 : Multiset ℕ).map (fun x => 2 * x + a)).filter (· < m) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro x hx hxm
    obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx
    omega
  have hav : ((z.2.1 : Multiset ℕ).map (fun x => 2 * x + b)).filter (· < m) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro x hx hxm
    obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx
    omega
  have has : (smallParts j z.2.2).filter (· < m) = smallParts j z.2.2 :=
    Multiset.filter_eq_self.mpr (fun x hx => ((mem_smallParts j z.2.2 x hx).2.2).trans_le hjm)
  simp only [hookParts, Multiset.filter_add, hau, hav, has, Multiset.zero_add,
    Multiset.add_zero, Multiset.filter_singleton, ite_eq_right (show ¬ a < m by omega)]
  change (0 : Multiset ℕ) + smallParts j z.2.2 = _
  exact zero_add _

private theorem hookShape_injective (n m d t j w a b : ℕ) (hb : b = 2 * j + 1)
    (ha : a = b + 2 * w) (hjm : 2 * j ≤ m) (hmb : m ≤ b)
    (z z' : HookShape d t j) (hz : z ∈ hookShapes n d t j w)
    (hz' : z' ∈ hookShapes n d t j w)
    (he : hookParts d t j a b z = hookParts d t j a b z') : z = z' := by
  have hC := congrArg (Multiset.filter (· < m)) he
  rw [hookParts_small d t j w m a b hb ha hjm hmb,
    hookParts_small d t j w m a b hb ha hjm hmb] at hC
  have hL : (z.1 : Multiset ℕ).map (fun x => 2 * x + a) +
      (z.2.1 : Multiset ℕ).map (fun x => 2 * x + b) =
      (z'.1 : Multiset ℕ).map (fun x => 2 * x + a) +
      (z'.2.1 : Multiset ℕ).map (fun x => 2 * x + b) := by
    apply add_right_cancel (b := ({a} : Multiset ℕ))
    apply add_right_cancel (b := smallParts j z'.2.2)
    simpa only [hookParts, hC, add_assoc, add_comm, add_left_comm] using he
  have hu (z : HookShape d t j) (x : ℕ)
      (hx : x ∈ (z.1 : Multiset ℕ).map (fun x => 2 * x + a)) : a ≤ x := by
    obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx
    omega
  have hv (z : HookShape d t j) (hz : z ∈ hookShapes n d t j w) (x : ℕ)
      (hx : x ∈ (z.2.1 : Multiset ℕ).map (fun x => 2 * x + b)) : x ≤ a := by
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    have hzy := Finset.mem_sym_iff.mp ((Finset.mem_product.mp
      (Finset.mem_product.mp hz).2).1) y hy
    have := Finset.mem_range.mp hzy
    omega
  obtain ⟨hU, hV⟩ := upper_split_unique a _ _ _ _ (hu z) (hv z hz) (hu z') (hv z' hz')
    (by simp) hL
  have hinj (v : ℕ) : Function.Injective (fun x : ℕ => 2 * x + v) := by
    intro x y he
    change 2 * x + v = 2 * y + v at he
    omega
  apply Prod.ext
  · exact Sym.coe_injective ((Multiset.map_injective (hinj a)) hU)
  · apply Prod.ext
    · exact Sym.coe_injective ((Multiset.map_injective (hinj b)) hV)
    · funext i
      have hi := congrArg (Multiset.count (2 * (i : ℕ) + 1)) hC
      simpa only [count_smallParts] using hi

private theorem partition_card_bound (n : ℕ) (p : n.Partition) : p.parts.card ≤ n := by
  let l := p.parts.sort (· ≥ ·)
  have hl : (↑l : Multiset ℕ) = p.parts := Multiset.sort_eq ..
  have h := List.length_le_sum_of_one_le l (fun x hx => p.parts_pos (by rw [← hl]; exact hx))
  simpa only [← Multiset.coe_card, ← Multiset.sum_coe, hl, p.parts_sum] using h


private theorem exists_hookShape (n m d t j w a b : ℕ) (hb : b = 2 * j + 1)
    (ha : a = b + 2 * w) (hjm : 2 * j ≤ m) (hmb : m ≤ b)
    (p : n.Partition) (hpo : p ∈ Nat.Partition.odds n)
    (hr : partitionRowLen p (d + 1) = a) (hc : partitionColLen p m = d + 1 + t) :
    ∃ z ∈ hookShapes n d t j w, p.parts = hookParts d t j a b z := by
  have ha1 : 1 ≤ a := by omega
  have hma : m ≤ a := by omega
  have hlen := row_card_bound n (d + 1) p (by omega)
  let l := p.parts.sort (· ≥ ·)
  have hl : (↑l : Multiset ℕ) = p.parts := Multiset.sort_eq ..
  have hdl : d < l.length := by have := hlen; simp [← hl] at this; omega
  have hat : l[d] = a := by
    have h := row_eq_sorted n (d + 1) p (by omega) hlen
    simpa only [hr, Nat.add_sub_cancel] using h.symm
  let u := l.take d
  let v := l.drop (d + 1)
  have hsplit : u ++ a :: v = l := by
    change l.take d ++ a :: l.drop (d + 1) = l
    rw [← hat, List.getElem_cons_drop hdl]
    exact List.take_append_drop d l
  have hparts : p.parts = ↑(u ++ a :: v) := by rw [hsplit, hl]
  have hparts' : p.parts = (↑u : Multiset ℕ) + a ::ₘ (↑v : Multiset ℕ) := hparts
  have hsorted : (u ++ a :: v).Pairwise (· ≥ ·) :=
    hsplit ▸ Multiset.pairwise_sort p.parts (· ≥ ·)
  obtain ⟨_, htail, huv⟩ := List.pairwise_append.mp hsorted
  obtain ⟨hva, _⟩ := List.pairwise_cons.mp htail
  have hua (x : ℕ) (hx : x ∈ u) : a ≤ x := huv x hx a List.mem_cons_self
  have huc : u.length = d := by simp [u, Nat.min_eq_left hdl.le]
  have hpodd (x : ℕ) (hx : x ∈ p.parts) : Odd x :=
    Nat.not_even_iff_odd.mp ((Finset.mem_filter.mp hpo).2 x hx)
  have haparity : a % 2 = 1 := by omega
  have hbparity : b % 2 = 1 := by omega
  let large := (↑v : Multiset ℕ).filter (m ≤ ·)
  let small := p.parts.filter (· < m)
  have hsc : small = (↑v : Multiset ℕ).filter (· < m) := by
    change p.parts.filter (· < m) = _
    rw [hparts']
    simp only [Multiset.filter_add, Multiset.filter_cons, ite_eq_right (show ¬ a < m by omega)]
    have huf : (↑u : Multiset ℕ).filter (· < m) = 0 :=
      Multiset.filter_eq_nil.mpr (fun x hx hxm => (hua x hx).not_gt (hxm.trans_le hma))
    rw [huf]
    exact zero_add _
  have hlc : large.card = t := by
    rw [partitionColLen, hparts'] at hc
    simp only [Multiset.filter_add,
      Multiset.filter_cons, ite_eq_left hma, Multiset.card_add] at hc
    have huf : (↑u : Multiset ℕ).filter (m ≤ ·) = ↑u :=
      Multiset.filter_eq_self.mpr (fun x hx => hma.trans (hua x hx))
    rw [huf, Multiset.coe_card, huc] at hc
    simp only [Multiset.card_singleton] at hc
    change ((↑v : Multiset ℕ).filter (m ≤ ·)).card = t
    omega
  have hpcard := partition_card_bound n p
  let U : Sym ℕ d := ⟨(↑u : Multiset ℕ).map (fun x => (x - a) / 2), by simp [huc]⟩
  let V : Sym ℕ t := ⟨large.map (fun x => (x - b) / 2), by simp [hlc]⟩
  let c : Fin j → ℕ := fun i => small.count (2 * (i : ℕ) + 1)
  have hu : U ∈ (Finset.range (n + 1)).sym d := by
    apply Finset.mem_sym_iff.mpr
    intro x hx
    change x ∈ (↑u : Multiset ℕ).map (fun x => (x - a) / 2) at hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    change y ∈ u at hy
    have hyn : y ≤ n := Nat.Partition.le_of_mem_parts (p := p) (by simp [hparts, hy])
    apply Finset.mem_range.mpr
    omega
  have hvl (x : ℕ) (hx : x ∈ large) : b ≤ x ∧ x ≤ a ∧ Odd x := by
    obtain ⟨hxv, hxm⟩ := Multiset.mem_filter.mp hx
    change x ∈ v at hxv
    have hxa := hva x hxv
    have hxo := hpodd x (by simp [hparts, hxv])
    have hxparity := Nat.odd_iff.mp hxo
    exact ⟨by omega, hxa, hxo⟩
  have hv : V ∈ (Finset.range (w + 1)).sym t := by
    apply Finset.mem_sym_iff.mpr
    intro x hx
    change x ∈ large.map (fun x => (x - b) / 2) at hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨_, hya, _⟩ := hvl y hy
    apply Finset.mem_range.mpr
    omega
  have hcv : c ∈ Fintype.piFinset (fun _ : Fin j => Finset.range (n + 1)) := by
    apply Fintype.mem_piFinset.mpr
    intro i
    apply Finset.mem_range.mpr
    have h := (Multiset.count_le_card (2 * (i : ℕ) + 1) small).trans
      (Multiset.card_le_card (Multiset.filter_le (· < m) p.parts))
    dsimp [c]
    omega
  have hs : smallParts j c = small := by
    apply smallParts_counts
    intro x hx
    obtain ⟨hxp, hxm⟩ := Multiset.mem_filter.mp hx
    have hxo := hpodd x hxp
    have hxparity := Nat.odd_iff.mp hxo
    exact ⟨hxo, by omega⟩
  have hU : (U : Multiset ℕ).map (fun x => 2 * x + a) = ↑u := by
    change ((↑u : Multiset ℕ).map (fun x => (x - a) / 2)).map (fun x => 2 * x + a) = _
    rw [Multiset.map_map]
    apply (Multiset.map_congr rfl ?_).trans (Multiset.map_id _)
    intro x hx
    change x ∈ u at hx
    have hxa := hua x hx
    have hxo := Nat.odd_iff.mp (hpodd x (by simp [hparts, hx]))
    dsimp [Function.comp_def]
    omega
  have hV : (V : Multiset ℕ).map (fun x => 2 * x + b) = large := by
    change (large.map (fun x => (x - b) / 2)).map (fun x => 2 * x + b) = _
    rw [Multiset.map_map]
    apply (Multiset.map_congr rfl ?_).trans (Multiset.map_id _)
    intro x hx
    obtain ⟨hxb, _, hxo⟩ := hvl x hx
    have hxparity := Nat.odd_iff.mp hxo
    dsimp [Function.comp_def]
    omega
  have hvs : large + small = (↑v : Multiset ℕ) := by
    rw [hsc]
    simpa only [large, Nat.not_le] using Multiset.filter_add_not (m ≤ ·) (↑v : Multiset ℕ)
  refine ⟨(U, V, c), Finset.mem_product.mpr ⟨hu, Finset.mem_product.mpr ⟨hv, hcv⟩⟩, ?_⟩
  rw [hookParts, hU, hV, hs, add_assoc, hvs]
  simpa only [add_assoc, Multiset.singleton_add] using hparts'



private noncomputable def oddPartPoch (j : ℕ) : ℚ⟦X⟧ :=
  ∏ i ∈ Finset.range j, (1 - X ^ (2 * i + 1))

private noncomputable def smallGF (n j : ℕ) : ℚ⟦X⟧ :=
  ∏ i : Fin j, ∑ c ∈ Finset.range (n + 1), X ^ ((2 * (i : ℕ) + 1) * c)

private theorem weighted_hookShapes (n d t j w a b : ℕ) :
    ∑ z ∈ hookShapes n d t j w, (X : ℚ⟦X⟧) ^ (hookParts d t j a b z).sum =
      X ^ ((d + 1) * a + t * b) * gaussBinom (X ^ 2) (d + n) d *
        gaussBinom (X ^ 2) (t + w) t * smallGF n j := by
  have hw (u : Sym ℕ d) (v : Sym ℕ t) (c : Fin j → ℕ) :
      (X : ℚ⟦X⟧) ^ (hookParts d t j a b (u, v, c)).sum =
        X ^ ((d + 1) * a + t * b) * (X ^ 2) ^ (u : Multiset ℕ).sum *
          (X ^ 2) ^ (v : Multiset ℕ).sum *
          ∏ i : Fin j, X ^ ((2 * (i : ℕ) + 1) * c i) := by
    rw [Finset.prod_pow_eq_pow_sum, hookParts_sum]
    simp only [pow_add, pow_mul]
  simp only [hookShapes, Finset.sum_product, hw]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, sum_sym_range, smallGF]
  rw [Finset.sum_prod_piFinset (Finset.range (n + 1))
    (fun i : Fin j => fun c => (X : ℚ⟦X⟧) ^ ((2 * (i : ℕ) + 1) * c))]

private theorem coeff_approx_inverse (n : ℕ) (D P f : ℚ⟦X⟧)
    (hD : constantCoeff D ≠ 0) (hP : X ^ (n + 1) ∣ D * P - 1) :
    coeff n (f * P) = coeff n (f * D⁻¹) := by
  have hu := PowerSeries.mul_inv_cancel D hD
  have he : f * P - f * D⁻¹ = (f * D⁻¹) * (D * P - 1) := by
    calc
      _ = (f * P) * (D * D⁻¹) - f * D⁻¹ := by rw [hu, mul_one]
      _ = _ := by ring
  have hd : X ^ (n + 1) ∣ f * P - f * D⁻¹ := by
    rw [he]
    exact dvd_mul_of_dvd_right hP _
  simpa only [map_sub, sub_eq_zero] using PowerSeries.X_pow_dvd_iff.mp hd n (by omega)

private theorem gauss_approx_inverse (n d : ℕ) :
    (X : ℚ⟦X⟧) ^ (n + 1) ∣
      qPochFin (X ^ 2) d * gaussBinom (X ^ 2) (d + n) d - 1 := by
  let I : Ideal ℚ⟦X⟧ := Ideal.span {(X : ℚ⟦X⟧) ^ (n + 1)}
  let F := Ideal.Quotient.mk I
  have hx : F X ^ (n + 1) = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have htail : F (qPochFin (X ^ 2) (d + n)) = F (qPochFin (X ^ 2) n) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.succ_add, qPochFin_succ, map_mul, ih, map_sub, map_one,
        ← pow_mul, map_pow,
        pow_eq_zero_of_le (show n + 1 ≤ 2 * (d + n + 1) by omega) hx,
        sub_zero, mul_one]
  have hg := gaussBinom_mul_qPochFin_mul_qPochFin (X ^ 2 : ℚ⟦X⟧) (d + n) d (by omega)
  simp only [Nat.add_sub_cancel_left] at hg
  have hun := PowerSeries.mul_inv_cancel (qPochFin (X ^ 2 : ℚ⟦X⟧) n)
    (by simp [qPochFin, map_prod])
  have hunit := IsUnit.of_mul_eq_one _ (map_mul_eq_one F hun)
  have hGP : F (qPochFin (X ^ 2) d * gaussBinom (X ^ 2) (d + n) d) = 1 := by
    apply hunit.mul_right_cancel
    rw [one_mul]
    calc
      _ = F (qPochFin (X ^ 2) (d + n)) := by
        simpa only [map_mul, mul_assoc, mul_left_comm, mul_comm] using congrArg F hg
      _ = _ := htail
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change F (qPochFin (X ^ 2) d * gaussBinom (X ^ 2) (d + n) d - 1) = 0
  simp only [map_sub, map_one, hGP, sub_self]

private theorem smallGF_approx_inverse (n j : ℕ) :
    (X : ℚ⟦X⟧) ^ (n + 1) ∣ oddPartPoch j * smallGF n j - 1 := by
  let I : Ideal ℚ⟦X⟧ := Ideal.span {(X : ℚ⟦X⟧) ^ (n + 1)}
  let F := Ideal.Quotient.mk I
  have hx : F X ^ (n + 1) = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have he : F (oddPartPoch j * smallGF n j) = 1 := by
    rw [oddPartPoch, ← Fin.prod_univ_eq_prod_range, smallGF, ← Finset.prod_mul_distrib, map_prod]
    apply Finset.prod_eq_one
    intro i _
    simp only [map_mul, map_sub, map_one, map_sum, map_pow, pow_mul]
    have hkill : (F X ^ (2 * (i : ℕ) + 1)) ^ (n + 1) = 0 := by
      rw [← pow_mul]
      apply pow_eq_zero_of_le _ hx
      have hle := Nat.mul_le_mul_right (n + 1) (show 1 ≤ 2 * (i : ℕ) + 1 by omega)
      omega
    have hg := geom_sum_mul (F X ^ (2 * (i : ℕ) + 1)) (n + 1)
    rw [hkill] at hg
    linear_combination -hg
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change F (oddPartPoch j * smallGF n j - 1) = 0
  simp only [map_sub, map_one, he, sub_self]

private theorem coeff_weighted_hookShapes (n d t j w a b : ℕ) :
    coeff n (∑ z ∈ hookShapes n d t j w,
      (X : ℚ⟦X⟧) ^ (hookParts d t j a b z).sum) =
      coeff n (X ^ ((d + 1) * a + t * b) *
        (qPochFin (X ^ 2) d * oddPartPoch j)⁻¹ * gaussBinom (X ^ 2) (t + w) t) := by
  rw [weighted_hookShapes]
  have hd : X ^ (n + 1) ∣
      (qPochFin (X ^ 2) d * oddPartPoch j) *
        (gaussBinom (X ^ 2) (d + n) d * smallGF n j) - 1 := by
    have h1 := gauss_approx_inverse n d
    have h2 := smallGF_approx_inverse n j
    convert dvd_add (dvd_mul_of_dvd_left h1 (oddPartPoch j * smallGF n j)) h2 using 1
    ring
  have hc := coeff_approx_inverse n (qPochFin (X ^ 2) d * oddPartPoch j)
    (gaussBinom (X ^ 2) (d + n) d * smallGF n j)
    (X ^ ((d + 1) * a + t * b) * gaussBinom (X ^ 2) (t + w) t)
    (by simp [qPochFin, oddPartPoch, map_prod]) hd
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hc


private theorem count_hookSlice (n m d t j w a b : ℕ) (hb : b = 2 * j + 1)
    (ha : a = b + 2 * w) (hjm : 2 * j ≤ m) (hmb : m ≤ b) :
    (((Nat.Partition.odds n).filter (fun p => d + 1 ≤ n ∧
      partitionRowLen p (d + 1) = a ∧ partitionColLen p m = d + 1 + t)).card : ℚ) =
      coeff n (X ^ ((d + 1) * a + t * b) *
        (qPochFin (X ^ 2) d * oddPartPoch j)⁻¹ * gaussBinom (X ^ 2) (t + w) t) := by
  let S := (hookShapes n d t j w).filter (fun z => n = (hookParts d t j a b z).sum)
  let Q := (Nat.Partition.odds n).filter (fun p => d + 1 ≤ n ∧
    partitionRowLen p (d + 1) = a ∧ partitionColLen p m = d + 1 + t)
  let assemble (z : HookShape d t j) (hz : z ∈ S) : n.Partition :=
    ⟨hookParts d t j a b z, fun hx => (hookParts_pos_odd d t j w a b hb ha z _ hx).1,
      (Finset.mem_filter.mp hz).2.symm⟩
  have hcard : S.card = Q.card := by
    apply Finset.card_bij assemble
    · intro z hz
      have hz' := (Finset.mem_filter.mp hz).1
      let p := assemble z hz
      have hp : p.parts = hookParts d t j a b z := rfl
      obtain ⟨hr, hc⟩ := hookParts_row_col n m d t j w a b hb ha hjm hmb z hz' p hp
      have hrow : 1 ≤ partitionRowLen p (d + 1) := by omega
      have hn := (row_card_bound n (d + 1) p hrow).trans (partition_card_bound n p)
      apply Finset.mem_filter.mpr
      refine ⟨?_, hn, hr, hc⟩
      change p ∈ Nat.Partition.odds n
      simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
        Finset.mem_univ, true_and]
      intro x hx
      exact Nat.not_even_iff_odd.mpr ((hookParts_pos_odd d t j w a b hb ha z x hx).2)
    · intro z hz z' hz' he
      apply hookShape_injective n m d t j w a b hb ha hjm hmb z z'
        (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz').1
      exact congrArg Nat.Partition.parts he
    · intro p hp
      obtain ⟨hpo, _, hr, hc⟩ := Finset.mem_filter.mp hp
      obtain ⟨z, hz, he⟩ := exists_hookShape n m d t j w a b hb ha hjm hmb p hpo hr hc
      have hn : n = (hookParts d t j a b z).sum := by rw [← he, p.parts_sum]
      exact ⟨z, Finset.mem_filter.mpr ⟨hz, hn⟩, Nat.Partition.ext he.symm⟩
  have hcoeff : (S.card : ℚ) = coeff n (∑ z ∈ hookShapes n d t j w,
      (X : ℚ⟦X⟧) ^ (hookParts d t j a b z).sum) := by
    rw [map_sum]
    exact (Finset.sum_boole (R := ℚ) (fun z => n = (hookParts d t j a b z).sum)
      (hookShapes n d t j w)).symm.trans (by simp only [coeff_X_pow])
  change (Q.card : ℚ) = _
  rw [← hcard, hcoeff, coeff_weighted_hookShapes]


@[expose] public section

/-- **Generating function for fixed column hooks of size $k$ in odd partitions.** Let $n$,
$m \ge 1$ and $k \ge 1$ be natural numbers and let $h < k$ be an integer.
For a partition $\lambda$, write $\lambda_r$ for its $r$-th largest part ($0$ if it has fewer
than $r$ parts), $\lambda'_m$ for the number of its parts that are at least $m$, and
$h_{r,m}(\lambda) = \lambda_r + \lambda'_m - r - m + 1$ for the hook length of the square $(r, m)$.
The partition $\lambda$ has an $h$-fixed hook in column $m$ at row $r$ when $r \ge 1$,
$m \le \lambda_r$ and $h_{r,m}(\lambda) = r + h$.
In $\mathbb{Q}[[q]]$ write $(q^2;q^2)_j = \prod_{i=1}^{j} (1 - q^{2i})$ and
$(q;q^2)_j = \prod_{i=0}^{j-1} (1 - q^{2i+1})$, and let $\binom{a}{b}_{q^2}$ be the Gaussian
binomial coefficient in $q^2$. Let $N$ be the number of partitions $\lambda$ of $n$ into odd
parts that have an $h$-fixed hook in column $m$ at some row $r \le n$ with
$h_{r,m}(\lambda) = k$. If $m$ is odd, $N$ is the coefficient of $q^n$ in
$$
\sum_{l} \frac{q^{k + l(k-h-1) + (m-1)(2k-h-l)}}{(q^2;q^2)_{k-h-1} (q;q^2)_{(m-1)/2}}
\binom{k-l+(l-1)/2}{k-l}_{q^2},
$$
the sum running over the odd $l$ with $1 \le l \le k$. If $m$ is even, $N$ is the coefficient
of $q^n$ in
$$
\sum_{l} \frac{q^{k + l(k-h-1) + (m-1)(2k-h-l) + (k-l)}}{(q^2;q^2)_{k-h-1} (q;q^2)_{m/2}}
\binom{k-l+(l-2)/2}{k-l}_{q^2},
$$
the sum running over the even $l$ with $1 \le l \le k$.

Source: Philip Cuthbertson, *Fixed Hooks in Arbitrary Columns of Partitions*, INTEGERS 25
(2025), Article A28, Theorem 12 (`integers-2025-A28-thm-12`). -/
public theorem fixedColumnHook_hook_odd_genFun (n m k : ℕ) (h : ℤ) (hm : 1 ≤ m)
    (hk : 1 ≤ k) (hh : h < k) :
    let oddPoch : ℕ → ℚ⟦X⟧ := fun j => ∏ i ∈ Finset.range j, (1 - X ^ (2 * i + 1))
    (((Nat.Partition.odds n).filter (fun p =>
        ((Finset.Icc 1 n).filter (fun s =>
          IsFixedColumnHook p m s h ∧ partitionHookLength p s m = k)).Nonempty)).card : ℚ) =
      coeff n (if Odd m then
        ∑ l ∈ (Finset.Icc 1 k).filter Odd,
          X ^ ((k : ℤ) + l * (k - h - 1) + (m - 1) * (2 * k - h - l)).toNat *
            (qPochFin ((X : ℚ⟦X⟧) ^ 2) ((k : ℤ) - h - 1).toNat * oddPoch ((m - 1) / 2))⁻¹ *
            gaussBinom (X ^ 2) (k - l + (l - 1) / 2) (k - l)
      else
        ∑ l ∈ (Finset.Icc 1 k).filter Even,
          X ^ ((k : ℤ) + l * (k - h - 1) + (m - 1) * (2 * k - h - l) + (k - l)).toNat *
            (qPochFin ((X : ℚ⟦X⟧) ^ 2) ((k : ℤ) - h - 1).toNat * oddPoch (m / 2))⁻¹ *
            gaussBinom (X ^ 2) (k - l + (l - 2) / 2) (k - l))
    := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  let d := (((k + 1) : ℤ) - h - 1).toNat
  have hd : (d : ℤ) = (k + 1) - h - 1 := Int.toNat_of_nonneg (by omega)
  dsimp only
  by_cases hom : Odd m
  · rw [ite_eq_left hom, count_by_l n m (k + 1) d h hm hd Odd (fun l ho _ => ho hom),
      map_sum]
    apply Finset.sum_congr rfl
    intro l hl
    obtain ⟨hl, hol⟩ := Finset.mem_filter.mp hl
    obtain ⟨hl1, hlk⟩ := Finset.mem_Icc.mp hl
    have hmparity := Nat.odd_iff.mp hom
    have hlparity := Nat.odd_iff.mp hol
    rw [odd_exponent m (k + 1) d l h hm hlk hd]
    exact count_hookSlice n m d ((k + 1) - l) ((m - 1) / 2) ((l - 1) / 2) (m + l - 1) m
      (by omega) (by omega) (by omega) le_rfl
  · have hem : Even m := Nat.not_odd_iff_even.mp hom
    rw [ite_eq_right hom, count_by_l n m (k + 1) d h hm hd Even (fun l _ he => he hem),
      map_sum]
    apply Finset.sum_congr rfl
    intro l hl
    obtain ⟨hl, hel⟩ := Finset.mem_filter.mp hl
    obtain ⟨hl1, hlk⟩ := Finset.mem_Icc.mp hl
    have hmparity := Nat.even_iff.mp hem
    have hlparity := Nat.even_iff.mp hel
    rw [even_exponent m (k + 1) d l h hm hlk hd]
    exact count_hookSlice n m d ((k + 1) - l) (m / 2) ((l - 2) / 2) (m + l - 1) (m + 1)
      (by omega) (by omega) (by omega) (by omega)

end

end MetaMathlibExt
