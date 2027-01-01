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

private theorem row_eq_of_split {n d a : ℕ} (p : n.Partition) {U V : Multiset ℕ}
    (hp : p.parts = U + a ::ₘ V) (hd : U.card = d) (hU : ∀ x ∈ U, a ≤ x)
    (hV : ∀ x ∈ V, x ≤ a) : partitionRowLen p (d + 1) = a := by
  have han : a ≤ n := Nat.Partition.le_of_mem_parts (p := p) (by simp [hp])
  have hrows : (Finset.Icc 1 n).filter (fun q => d + 1 ≤ partitionColLen p q) =
      Finset.Icc 1 a := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc, partitionColLen, hp, Multiset.filter_add,
      Multiset.card_add]
    by_cases hq : q ≤ a
    · rw [Multiset.filter_eq_self.mpr (fun x hx => hq.trans (hU x hx)), hd,
        Multiset.filter_cons_of_pos V hq, Multiset.card_cons]
      omega
    · have hc := Multiset.card_le_card (Multiset.filter_le (q ≤ ·) U)
      rw [Multiset.filter_cons_of_neg V hq, Multiset.filter_eq_nil.mpr
        (fun x (hx : x ∈ V) hqx => hq (hqx.trans (hV x hx))), Multiset.card_zero]
      omega
  rw [partitionRowLen, hrows, Nat.card_Icc, Nat.add_sub_cancel]

private theorem row_card_bound (n s : ℕ) (p : n.Partition)
    (hrow : 1 ≤ partitionRowLen p s) : s ≤ p.parts.card := by
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hrow
  have hjs := (Finset.mem_filter.mp hj).2
  exact hjs.trans (Multiset.card_le_card (Multiset.filter_le _ _))

private theorem exists_row_split {n d : ℕ} (p : n.Partition)
    (hrow : 1 ≤ partitionRowLen p (d + 1)) :
    ∃ U V : Multiset ℕ, p.parts = U + partitionRowLen p (d + 1) ::ₘ V ∧ U.card = d ∧
      (∀ x ∈ U, partitionRowLen p (d + 1) ≤ x) ∧ ∀ x ∈ V, x ≤ partitionRowLen p (d + 1) := by
  let l := p.parts.sort (· ≥ ·)
  have hdl : d < l.length := by simpa [l] using row_card_bound n (d + 1) p hrow
  have hs : l.take d ++ l[d] :: l.drop (d + 1) = l := by
    rw [List.getElem_cons_drop hdl, List.take_append_drop]
  have hl : l.Pairwise (· ≥ ·) := Multiset.pairwise_sort p.parts (· ≥ ·)
  rw [← hs] at hl
  obtain ⟨_, hV, hU⟩ := List.pairwise_append.mp hl
  have hp : p.parts = (l.take d : Multiset ℕ) + l[d] ::ₘ (l.drop (d + 1) : Multiset ℕ) :=
    (Multiset.sort_eq p.parts (· ≥ ·)).symm.trans (congrArg _ hs.symm)
  have hd : (l.take d : Multiset ℕ).card = d := by simp [hdl.le]
  have hU' (x : ℕ) (hx : x ∈ l.take d) : l[d] ≤ x := hU x hx _ List.mem_cons_self
  rw [row_eq_of_split p hp hd hU' (List.pairwise_cons.mp hV).1]
  exact ⟨_, _, hp, hd, hU', (List.pairwise_cons.mp hV).1⟩

private theorem qualifying_parameters (n m k d : ℕ) (hm : 1 ≤ m)
    (p : n.Partition) (hp : p ∈ Nat.Partition.odds n) (hr : m ≤ partitionRowLen p (d + 1))
    (hk : partitionHookLength p (d + 1) m = k) :
    partitionRowLen p (d + 1) - m + 1 ∈ Finset.Icc 1 k ∧
      (Odd (partitionRowLen p (d + 1) - m + 1) ↔ Odd m) := by
  obtain ⟨U, V, hs, hU, hUa, _⟩ := exists_row_split p (hm.trans hr)
  have ho := Nat.not_even_iff_odd.mp ((Finset.mem_filter.mp hp).2 (partitionRowLen p (d + 1))
    (by rw [hs]; simp))
  have hcol : d + 1 ≤ partitionColLen p m := by
    rw [partitionColLen, hs, Multiset.filter_add, Multiset.filter_cons_of_pos V hr,
      Multiset.filter_eq_self.mpr (fun x hx => hr.trans (hUa x hx)), Multiset.card_add, hU,
      Multiset.card_cons]
    omega
  unfold partitionHookLength at hk
  simp only [Nat.odd_iff, Finset.mem_Icc] at *
  omega

private theorem count_by_l (n m k d : ℕ) (h : ℤ) (hm : 1 ≤ m)
    (hd : (d : ℤ) = k - h - 1) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ l, (Odd l ↔ Odd m) → P l) :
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
    obtain ⟨_, hmr, hk⟩ := (qualifying_row_iff n m k d h hm hd p).mp hpq
    obtain ⟨hl, ho⟩ := qualifying_parameters n m k d hm p hpo hmr hk
    exact Finset.mem_filter.mpr ⟨hl, hP _ ho⟩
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

private theorem hook_exponent (m k d l : ℕ) (h : ℤ) (hm : 1 ≤ m)
    (hl : l ≤ k) (hd : (d : ℤ) = k - h - 1) :
    (k : ℤ) + l * (k - h - 1) + (m - 1) * (2 * k - h - l) =
      ((d + 1) * (m + l - 1) + (k - l) * m : ℕ) := by
  push_cast [Nat.cast_sub (by omega : 1 ≤ m + l), Nat.cast_sub hl]
  rw [hd]
  ring

private def smallParts (j : ℕ) (c : Fin j → ℕ) : Multiset ℕ :=
  ∑ i : Fin j, Multiset.replicate (c i) (2 * (i : ℕ) + 1)

private theorem mem_smallParts (j : ℕ) (c : Fin j → ℕ) (x : ℕ)
    (hx : x ∈ smallParts j c) : Odd x ∧ x < 2 * j := by
  obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp hx
  rw [Multiset.eq_of_mem_replicate hi]
  exact ⟨odd_two_mul_add_one _, by omega⟩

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
  (z.1 : Multiset ℕ).map (fun x => 2 * x + a) +
    a ::ₘ ((z.2.1 : Multiset ℕ).map (fun x => 2 * x + b) + smallParts j z.2.2)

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
  simp only [hookParts, Multiset.sum_add, Multiset.sum_cons, hu, Sym.card_coe, sum_smallParts]
  ring

private theorem hookParts_odd (d t j w a b : ℕ)
    (hb : b = 2 * j + 1) (ha : a = b + 2 * w) (z : HookShape d t j) :
    ∀ x ∈ hookParts d t j a b z, Odd x := by
  intro x hx
  simp only [hookParts, Multiset.mem_add, Multiset.mem_cons, Multiset.mem_map] at hx
  rcases hx with ⟨y, _, rfl⟩ | rfl | ⟨y, _, rfl⟩ | hx
  iterate 3 rw [Nat.odd_iff]; omega
  exact (mem_smallParts j z.2.2 x hx).1

private theorem hookParts_bounds (n m d t j w a b : ℕ)
    (ha : a = b + 2 * w) (hjm : 2 * j ≤ m) (hmb : m ≤ b)
    (z : HookShape d t j) (hz : z ∈ hookShapes n d t j w) :
    (∀ x ∈ (z.1 : Multiset ℕ).map (fun x => 2 * x + a), a ≤ x) ∧
      (∀ x ∈ (z.2.1 : Multiset ℕ).map (fun x => 2 * x + b), m ≤ x) ∧
      (∀ x ∈ smallParts j z.2.2, x < m) ∧
      ∀ x ∈ (z.2.1 : Multiset ℕ).map (fun x => 2 * x + b) + smallParts j z.2.2, x ≤ a := by
  have hC (x : ℕ) (hx : x ∈ smallParts j z.2.2) : x < m :=
    (mem_smallParts j z.2.2 x hx).2.trans_le hjm
  simp only [Multiset.mem_add, Multiset.mem_map]
  refine ⟨?_, ?_, hC, ?_⟩
  · rintro _ ⟨y, _, rfl⟩
    omega
  · rintro _ ⟨y, _, rfl⟩
    omega
  · rintro x (⟨y, hy, rfl⟩ | hx)
    · have := Finset.mem_range.mp (Finset.mem_sym_iff.mp
        (Finset.mem_product.mp (Finset.mem_product.mp hz).2).1 y hy)
      omega
    · have := hC x hx
      omega

private theorem hookParts_row_col (n m d t j w a b : ℕ)
    (ha : a = b + 2 * w) (hjm : 2 * j ≤ m) (hmb : m ≤ b)
    (z : HookShape d t j) (hz : z ∈ hookShapes n d t j w)
    (p : n.Partition) (hp : p.parts = hookParts d t j a b z) :
    partitionRowLen p (d + 1) = a ∧ partitionColLen p m = d + 1 + t := by
  obtain ⟨hU, hV, hC, hVC⟩ := hookParts_bounds n m d t j w a b ha hjm hmb z hz
  refine ⟨row_eq_of_split p hp (by simp) hU hVC, ?_⟩
  have hma : m ≤ a := by omega
  rw [partitionColLen, hp, hookParts, Multiset.filter_add, Multiset.filter_cons_of_pos _ hma,
    Multiset.filter_add, Multiset.filter_eq_self.mpr (fun x hx => hma.trans (hU x hx)),
    Multiset.filter_eq_self.mpr hV,
    Multiset.filter_eq_nil.mpr (fun x hx => (hC x hx).not_ge)]
  simp
  omega

private theorem smallParts_counts (j : ℕ) (S : Multiset ℕ)
    (hs : ∀ x ∈ S, Odd x ∧ x < 2 * j) :
    smallParts j (fun i => S.count (2 * (i : ℕ) + 1)) = S := by
  apply Multiset.ext.mpr
  intro x
  by_cases hx : Odd x ∧ x < 2 * j
  · obtain ⟨⟨i, rfl⟩, hi⟩ := hx
    exact count_smallParts j _ ⟨i, by omega⟩
  · rw [Multiset.count_eq_zero_of_notMem (fun h => hx (hs x h)),
      Multiset.count_eq_zero_of_notMem (fun h => hx (mem_smallParts j _ x h))]

private theorem upper_split_unique (a : ℕ) (U V U' V' : Multiset ℕ)
    (hu : ∀ x ∈ U, a ≤ x) (hv : ∀ x ∈ V, x ≤ a)
    (hu' : ∀ x ∈ U', a ≤ x) (hv' : ∀ x ∈ V', x ≤ a)
    (hc : U.card = U'.card) (he : U + V = U' + V') : U = U' ∧ V = V' := by
  have hs (U V : Multiset ℕ) (hu : ∀ x ∈ U, a ≤ x) (hv : ∀ x ∈ V, x ≤ a) :
      (U.sort (· ≥ ·) ++ V.sort (· ≥ ·)).Pairwise (· ≥ ·) :=
    List.pairwise_append.mpr ⟨Multiset.pairwise_sort .., Multiset.pairwise_sort .., fun x hx y hy =>
      (hv y ((Multiset.mem_sort _).mp hy)).trans (hu x ((Multiset.mem_sort _).mp hx))⟩
  have hl := List.Perm.eq_of_pairwise' (hs U V hu hv) (hs U' V' hu' hv')
    (Multiset.coe_eq_coe.mp (by simpa only [← Multiset.coe_add, Multiset.sort_eq] using he))
  obtain ⟨h1, h2⟩ := List.append_inj hl (by simpa using hc)
  exact ⟨by rw [← Multiset.sort_eq U (· ≥ ·), h1, Multiset.sort_eq],
    by rw [← Multiset.sort_eq V (· ≥ ·), h2, Multiset.sort_eq]⟩

private theorem hookShape_injective (n m d t j w a b : ℕ)
    (ha : a = b + 2 * w) (hjm : 2 * j ≤ m) (hmb : m ≤ b)
    (z z' : HookShape d t j) (hz : z ∈ hookShapes n d t j w)
    (hz' : z' ∈ hookShapes n d t j w)
    (he : hookParts d t j a b z = hookParts d t j a b z') : z = z' := by
  obtain ⟨hU, hV, hC, hVC⟩ := hookParts_bounds n m d t j w a b ha hjm hmb z hz
  obtain ⟨hU', hV', hC', hVC'⟩ := hookParts_bounds n m d t j w a b ha hjm hmb z' hz'
  obtain ⟨h1, h⟩ := upper_split_unique a _ _ _ _ hU (Multiset.forall_mem_cons.mpr ⟨le_rfl, hVC⟩)
    hU' (Multiset.forall_mem_cons.mpr ⟨le_rfl, hVC'⟩) (by simp) he
  obtain ⟨h2, h3⟩ := upper_split_unique m _ _ _ _ hV (fun x hx => (hC x hx).le)
    hV' (fun x hx => (hC' x hx).le) (by simp) ((Multiset.cons_inj_right a).mp h)
  have hinj (v : ℕ) : Function.Injective (fun x : ℕ => 2 * x + v) := fun x y he => by
    dsimp only at he
    omega
  refine Prod.ext (Sym.coe_injective (Multiset.map_injective (hinj a) h1))
    (Prod.ext (Sym.coe_injective (Multiset.map_injective (hinj b) h2)) (funext fun i => ?_))
  simpa only [count_smallParts] using congrArg (Multiset.count (2 * (i : ℕ) + 1)) h3

private theorem partition_card_bound (n : ℕ) (p : n.Partition) : p.parts.card ≤ n := by
  simpa [p.parts_sum] using Multiset.card_nsmul_le_sum (fun x hx => p.parts_pos (i := x) hx)

private theorem exists_map_two_mul_add (b : ℕ) (hb : Odd b) (S : Multiset ℕ)
    (hS : ∀ x ∈ S, b ≤ x ∧ Odd x) : ∃ T : Multiset ℕ, T.map (fun x => 2 * x + b) = S := by
  refine ⟨S.map (fun x => (x - b) / 2), ?_⟩
  rw [Multiset.map_map]
  refine (Multiset.map_congr rfl fun x hx => ?_).trans (Multiset.map_id S)
  have h := hS x hx
  rw [Nat.odd_iff] at hb h
  dsimp
  omega

private theorem exists_hookShape (n m d t j w a b : ℕ) (hb : b = 2 * j + 1)
    (ha : a = b + 2 * w) (hjm : 2 * j ≤ m) (hmb : m ≤ b)
    (p : n.Partition) (hpo : p ∈ Nat.Partition.odds n)
    (hr : partitionRowLen p (d + 1) = a) (hc : partitionColLen p m = d + 1 + t) :
    ∃ z ∈ hookShapes n d t j w, p.parts = hookParts d t j a b z := by
  have hma : m ≤ a := by omega
  obtain ⟨u, v, hparts, huc, hua, hva⟩ := exists_row_split p (d := d) (by omega)
  rw [hr] at hparts hua hva
  have hpodd (x : ℕ) (hx : x ∈ p.parts) : Odd x :=
    Nat.not_even_iff_odd.mp ((Finset.mem_filter.mp hpo).2 x hx)
  have hvp (x : ℕ) (hx : x ∈ v) : x ∈ p.parts := by simp [hparts, hx]
  have hvs : v.filter (m ≤ ·) + v.filter (· < m) = v := by
    simpa only [Nat.not_le] using Multiset.filter_add_not (m ≤ ·) v
  have hlc : (v.filter (m ≤ ·)).card = t := by
    rw [partitionColLen, hparts, Multiset.filter_add, Multiset.filter_cons_of_pos v hma,
      Multiset.filter_eq_self.mpr (fun x hx => hma.trans (hua x hx)), Multiset.card_add,
      Multiset.card_cons] at hc
    change _ + ((v.filter (m ≤ ·)).card + 1) = _ at hc
    omega
  obtain ⟨U, hU⟩ := exists_map_two_mul_add a (Nat.odd_iff.mpr (by omega)) u
    (fun x hx => ⟨hua x hx, hpodd x (by simp [hparts, hx])⟩)
  obtain ⟨V, hV⟩ := exists_map_two_mul_add b (Nat.odd_iff.mpr (by omega)) (v.filter (m ≤ ·))
    (fun x hx => by
      obtain ⟨hxv, hxm⟩ := Multiset.mem_filter.mp hx
      have hxo := hpodd x (hvp x hxv)
      have := Nat.odd_iff.mp hxo
      exact ⟨by omega, hxo⟩)
  have hs := smallParts_counts j (v.filter (· < m)) (fun x hx => by
    obtain ⟨hxv, hxm⟩ := Multiset.mem_filter.mp hx
    have hxo := hpodd x (hvp x hxv)
    have := Nat.odd_iff.mp hxo
    exact ⟨hxo, by omega⟩)
  have hp : p.parts = U.map (fun x => 2 * x + a) +
      a ::ₘ (V.map (fun x => 2 * x + b) + v.filter (· < m)) := by rw [hU, hV, hvs, hparts]
  refine ⟨(⟨U, by rw [← huc, ← hU, Multiset.card_map]⟩,
    ⟨V, by rw [← hlc, ← hV, Multiset.card_map]⟩, _), Finset.mem_product.mpr
      ⟨Finset.mem_sym_iff.mpr fun x hx => ?_, Finset.mem_product.mpr
        ⟨Finset.mem_sym_iff.mpr fun x hx => ?_, Fintype.mem_piFinset.mpr fun i => ?_⟩⟩,
    by rw [hookParts, hs]; exact hp⟩
  · have hxu : 2 * x + a ∈ u := hU ▸ Multiset.mem_map_of_mem _ hx
    have := Nat.Partition.le_of_mem_parts (p := p) (by simp [hparts, hxu] : 2 * x + a ∈ p.parts)
    exact Finset.mem_range.mpr (by omega)
  · have hxv : 2 * x + b ∈ v.filter (m ≤ ·) := hV ▸ Multiset.mem_map_of_mem _ hx
    have := hva _ (Multiset.mem_filter.mp hxv).1
    exact Finset.mem_range.mpr (by omega)
  · have h := (Multiset.count_le_card (2 * (i : ℕ) + 1) (v.filter (· < m))).trans
      (Multiset.card_le_card (Multiset.filter_le _ _))
    have hn := partition_card_bound n p
    simp only [hparts, Multiset.card_add, Multiset.card_cons] at hn
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (h.trans (by omega)))

private noncomputable def oddPartPoch (j : ℕ) : ℚ⟦X⟧ :=
  ∏ i ∈ Finset.range j, (1 - X ^ (2 * i + 1))

private noncomputable def smallGF (n j : ℕ) : ℚ⟦X⟧ :=
  ∏ i : Fin j, ∑ c ∈ Finset.range (n + 1), X ^ ((2 * (i : ℕ) + 1) * c)

private theorem weighted_hookShapes (n d t j w a b : ℕ) :
    ∑ z ∈ hookShapes n d t j w, (X : ℚ⟦X⟧) ^ (hookParts d t j a b z).sum =
      X ^ ((d + 1) * a + t * b) * gaussBinom (X ^ 2) (d + n) n *
        gaussBinom (X ^ 2) (t + w) t * smallGF n j := by
  have hw (u : Sym ℕ d) (v : Sym ℕ t) (c : Fin j → ℕ) :
      (X : ℚ⟦X⟧) ^ (hookParts d t j a b (u, v, c)).sum =
        X ^ ((d + 1) * a + t * b) * (X ^ 2) ^ (u : Multiset ℕ).sum *
          (X ^ 2) ^ (v : Multiset ℕ).sum *
          ∏ i : Fin j, X ^ ((2 * (i : ℕ) + 1) * c i) := by
    rw [Finset.prod_pow_eq_pow_sum, hookParts_sum]
    simp only [pow_add, pow_mul]
  have hsymm : gaussBinom ((X : ℚ⟦X⟧) ^ 2) (t + w) w = gaussBinom (X ^ 2) (t + w) t := by
    have h0 (m : ℕ) : qPochFin ((X : ℚ⟦X⟧) ^ 2) m ≠ 0 := fun h => by
      simpa [qPochFin, map_prod] using congrArg constantCoeff h
    have h1 := gaussBinom_mul_qPochFin_mul_qPochFin ((X : ℚ⟦X⟧) ^ 2) (t + w) w (by omega)
    have h2 := gaussBinom_mul_qPochFin_mul_qPochFin ((X : ℚ⟦X⟧) ^ 2) (t + w) t (by omega)
    rw [Nat.add_sub_cancel, mul_right_comm] at h1
    rw [Nat.add_sub_cancel_left] at h2
    exact mul_right_cancel₀ (h0 t) (mul_right_cancel₀ (h0 w) (h1.trans h2.symm))
  simp only [hookShapes, Finset.sum_product, hw]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, sum_sym_range_pow_sum_eq_gaussBinom, hsymm,
    smallGF]
  rw [Finset.sum_prod_piFinset (Finset.range (n + 1))
    (fun i : Fin j => fun c => (X : ℚ⟦X⟧) ^ ((2 * (i : ℕ) + 1) * c))]

private theorem coeff_mul_smallGF (n j : ℕ) (f : ℚ⟦X⟧) :
    coeff n (f * smallGF n j) = coeff n (f * (oddPartPoch j)⁻¹) := by
  have he : smallGF n j =
      (oddPartPoch j)⁻¹ * ∏ i : Fin j, (1 - X ^ ((2 * (i : ℕ) + 1) * (n + 1))) := by
    rw [mul_comm, eq_mul_inv_iff_mul_eq (by simp [oddPartPoch, map_prod]),
      oddPartPoch, ← Fin.prod_univ_eq_prod_range, smallGF, ← Finset.prod_mul_distrib]
    simp only [pow_mul, geom_sum_mul_neg]
  rw [he, ← mul_assoc]
  apply coeff_mul_prod_one_sub_of_lt_order
  intro i _
  rw [order_X_pow]
  exact_mod_cast (by nlinarith : n < (2 * (i : ℕ) + 1) * (n + 1))

private theorem coeff_weighted_hookShapes (n d t j w a b : ℕ) :
    coeff n (∑ z ∈ hookShapes n d t j w,
      (X : ℚ⟦X⟧) ^ (hookParts d t j a b z).sum) =
      coeff n (X ^ ((d + 1) * a + t * b) *
        (qPochFin (X ^ 2) d * oddPartPoch j)⁻¹ * gaussBinom (X ^ 2) (t + w) t) := by
  rw [weighted_hookShapes, mul_right_comm _ (gaussBinom (X ^ 2) (d + n) n),
    mul_right_comm _ (gaussBinom (X ^ 2) (d + n) n),
    coeff_mul_gaussBinom_eq_coeff_mul_inv_qPochFin (q := X ^ 2) (by simp),
    mul_right_comm _ (smallGF n j),
    coeff_mul_smallGF, PowerSeries.mul_inv_rev]
  congr 1
  ring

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
    ⟨hookParts d t j a b z, fun hx => (hookParts_odd d t j w a b hb ha z _ hx).pos,
      (Finset.mem_filter.mp hz).2.symm⟩
  have hcard : S.card = Q.card := by
    apply Finset.card_bij assemble
    · intro z hz
      have hz' := (Finset.mem_filter.mp hz).1
      let p := assemble z hz
      have hp : p.parts = hookParts d t j a b z := rfl
      obtain ⟨hr, hc⟩ := hookParts_row_col n m d t j w a b ha hjm hmb z hz' p hp
      have hrow : 1 ≤ partitionRowLen p (d + 1) := by omega
      have hn := (row_card_bound n (d + 1) p hrow).trans (partition_card_bound n p)
      apply Finset.mem_filter.mpr
      refine ⟨?_, hn, hr, hc⟩
      change p ∈ Nat.Partition.odds n
      simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
        Finset.mem_univ, true_and]
      intro x hx
      exact Nat.not_even_iff_odd.mpr (hookParts_odd d t j w a b hb ha z x hx)
    · intro z hz z' hz' he
      apply hookShape_injective n m d t j w a b ha hjm hmb z z'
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
  · rw [ite_eq_left hom, count_by_l n m (k + 1) d h hm hd Odd (fun l hl => hl.mpr hom),
      map_sum]
    apply Finset.sum_congr rfl
    intro l hl
    obtain ⟨hl, hol⟩ := Finset.mem_filter.mp hl
    obtain ⟨hl1, hlk⟩ := Finset.mem_Icc.mp hl
    have hmparity := Nat.odd_iff.mp hom
    have hlparity := Nat.odd_iff.mp hol
    rw [hook_exponent m (k + 1) d l h hm hlk hd, Int.toNat_natCast]
    exact count_hookSlice n m d ((k + 1) - l) ((m - 1) / 2) ((l - 1) / 2) (m + l - 1) m
      (by omega) (by omega) (by omega) le_rfl
  · have hem : Even m := Nat.not_odd_iff_even.mp hom
    rw [ite_eq_right hom, count_by_l n m (k + 1) d h hm hd Even
      (fun l hl => Nat.not_odd_iff_even.mp (mt hl.mp hom)),
      map_sum]
    apply Finset.sum_congr rfl
    intro l hl
    obtain ⟨hl, hel⟩ := Finset.mem_filter.mp hl
    obtain ⟨hl1, hlk⟩ := Finset.mem_Icc.mp hl
    have hmparity := Nat.even_iff.mp hem
    have hlparity := Nat.even_iff.mp hel
    rw [hook_exponent m (k + 1) d l h hm hlk hd, ← Nat.cast_sub hlk, ← Nat.cast_add,
      Int.toNat_natCast, add_assoc ((d + 1) * _), ← Nat.mul_succ]
    exact count_hookSlice n m d ((k + 1) - l) (m / 2) ((l - 2) / 2) (m + l - 1) (m + 1)
      (by omega) (by omega) (by omega) (by omega)

end

end MetaMathlibExt
