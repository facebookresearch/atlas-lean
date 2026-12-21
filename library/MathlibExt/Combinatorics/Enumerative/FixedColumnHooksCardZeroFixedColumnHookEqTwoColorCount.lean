/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FixedColumnHooks
import Mathlib.Data.Finset.Sym
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Zero-fixed hooks in column `m` and two-colored partitions

A partition with a `0`-fixed hook in column `m` splits into its parts below `m` and the rest.
The rest is cut at the hook row into the rows above and below it, while a pair `(μ, L)` is cut
at the parts equal to `L`. Both cuttings have the same generating function, by the product
formula for Gaussian binomial coefficients.

Source: Philip Cuthbertson, *Fixed Hooks in Arbitrary Columns of Partitions*, INTEGERS 25
(2025), Article A28, Theorem 1 (`integers-2025-A28-thm-1`).
-/

namespace MetaMathlibExt

namespace card_zeroFixedColumnHook_eq_twoColor_count

open Finset PowerSeries MathlibExt

/-! ### Column counts and the hook row -/

/-- The number of elements of `M` that are at least `y`. -/
private def cnt (M : Multiset ℕ) (y : ℕ) : ℕ := (M.filter (y ≤ ·)).card

private theorem cnt_antitone (M : Multiset ℕ) {x y : ℕ} (h : x ≤ y) : cnt M y ≤ cnt M x :=
  Multiset.card_le_card (Multiset.monotone_filter_right _ fun _ hz => h.trans hz)

private theorem cnt_add (M N : Multiset ℕ) (y : ℕ) : cnt (M + N) y = cnt M y + cnt N y := by
  simp only [cnt, Multiset.filter_add, Multiset.card_add]

private theorem cnt_of_ge {M : Multiset ℕ} {y : ℕ} (h : ∀ x ∈ M, y ≤ x) : cnt M y = M.card := by
  rw [cnt, Multiset.filter_eq_self.mpr h]

private theorem cnt_of_lt {M : Multiset ℕ} {y : ℕ} (h : ∀ x ∈ M, x < y) : cnt M y = 0 := by
  rw [cnt, Multiset.filter_eq_nil.mpr fun x hx => Nat.not_le.mpr (h x hx), Multiset.card_zero]

private theorem cnt_le_card (M : Multiset ℕ) (y : ℕ) : cnt M y ≤ M.card :=
  Multiset.card_le_card (Multiset.filter_le _ _)

private theorem card_parts_le {n : ℕ} (p : n.Partition) : p.parts.card ≤ n := by
  simpa [p.parts_sum] using
    Multiset.card_nsmul_le_sum (s := p.parts) (a := 1) (fun _ hx => p.parts_pos hx)

private theorem le_row_iff {n r j : ℕ} (p : n.Partition) (hr : 1 ≤ r) (hj : 1 ≤ j) :
    j ≤ partitionRowLen p r ↔ r ≤ partitionColLen p j := by
  have col_antitone : Antitone (partitionColLen p) := fun _ _ h => cnt_antitone p.parts h
  constructor
  · intro hrow
    by_contra! hcol
    have hs : ((Icc 1 n).filter (fun i => r ≤ partitionColLen p i)) ⊆ Icc 1 (j - 1) := by
      intro i hi
      obtain ⟨hi, hri⟩ := mem_filter.mp hi
      refine mem_Icc.mpr ⟨(mem_Icc.mp hi).1, ?_⟩
      by_contra! hij
      exact hcol.not_ge (hri.trans (col_antitone (show j ≤ i by omega)))
    have hc := card_le_card hs
    rw [Nat.card_Icc] at hc
    unfold partitionRowLen at hrow
    omega
  · intro hcol
    have hjn : j ≤ n := by
      by_contra! hjn
      have hz : p.parts.filter (j ≤ ·) = 0 := Multiset.filter_eq_nil.mpr fun _ hx h =>
        hjn.not_ge (h.trans (Nat.Partition.le_of_mem_parts hx))
      simp [partitionColLen, hz] at hcol
      omega
    have hs : Icc 1 j ⊆ (Icc 1 n).filter (fun i => r ≤ partitionColLen p i) := by
      intro i hi
      obtain ⟨hi, hij⟩ := mem_Icc.mp hi
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hi, hij.trans hjn⟩, hcol.trans (col_antitone hij)⟩
    simpa [Nat.card_Icc, partitionRowLen] using card_le_card hs

private theorem row_eq_iff {n s x : ℕ} (p : n.Partition) (hs : 1 ≤ s) (hx : 1 ≤ x) :
    partitionRowLen p s = x ↔ cnt p.parts (x + 1) < s ∧ s ≤ cnt p.parts x := by
  have col (y : ℕ) : partitionColLen p y = cnt p.parts y := rfl
  have h1 := le_row_iff p hs hx
  have h2 := le_row_iff p hs (show 1 ≤ x + 1 by omega)
  rw [col] at h1 h2
  constructor
  · rintro rfl
    refine ⟨Nat.lt_of_not_le fun h' => ?_, h1.mp le_rfl⟩
    have := h2.mpr h'
    omega
  · rintro ⟨hlt, hle⟩
    have := h1.mpr hle
    have : ¬ x + 1 ≤ partitionRowLen p s := fun h => (Nat.not_le.mpr hlt) (h2.mp h)
    omega

/-- The hook data: the hook row is row `l + j`, its part is `l + m - 1`, and `j` rows of the
column lie below it. -/
private def HookData (M : Multiset ℕ) (m l j : ℕ) : Prop :=
  1 ≤ l ∧ cnt M m = l + 2 * j ∧ cnt M (l + m) < l + j ∧ l + j ≤ cnt M (l + m - 1)

private theorem hook_iff {n m : ℕ} (hm : 1 ≤ m) (p : n.Partition) :
    ((Icc 1 n).filter (fun s => IsFixedColumnHook p m s 0)).Nonempty ↔
      ∃ l j, HookData p.parts m l j := by
  have col (y : ℕ) : partitionColLen p y = cnt p.parts y := rfl
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨-, hs1, -, hmr, hh⟩ := mem_filter.mp hs
    have h := (row_eq_iff p hs1 (show 1 ≤ partitionRowLen p s by omega)).mp rfl
    have hcm := cnt_antitone p.parts hmr
    simp only [partitionHookLength, col] at hh
    generalize partitionRowLen p s = x at h hmr hh hcm
    obtain ⟨hlt, hle⟩ := h
    refine ⟨x - m + 1, s - (x - m + 1), by omega, by omega, ?_, ?_⟩
    · rw [show x - m + 1 + m = x + 1 by omega]
      omega
    · rw [show x - m + 1 + m - 1 = x by omega]
      omega
  · rintro ⟨l, j, hl, hc, hlt, hle⟩
    have hrow : partitionRowLen p (l + j) = l + m - 1 := by
      apply (row_eq_iff p (by omega) (by omega)).mpr
      rw [show l + m - 1 + 1 = l + m by omega]
      exact ⟨hlt, hle⟩
    have hn := card_parts_le p
    have hcard := cnt_le_card p.parts (l + m - 1)
    refine ⟨l + j, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by omega, hm, by omega, ?_⟩⟩
    simp only [partitionHookLength, hrow, col, hc]
    omega

/-! ### Splitting off the parts below `m` -/

private theorem hookData_add_small {M N : Multiset ℕ} {m l j : ℕ} (hN : ∀ x ∈ N, x < m) :
    HookData (M + N) m l j ↔ HookData M m l j := by
  have e (y : ℕ) (hy : m ≤ y) : cnt (M + N) y = cnt M y := by
    rw [cnt_add, cnt_of_lt (fun x hx => (hN x hx).trans_le hy), add_zero]
  constructor
  · rintro ⟨hl, h1, h2, h3⟩
    rw [e _ le_rfl] at h1
    rw [e _ (by omega)] at h2
    rw [e _ (by omega)] at h3
    exact ⟨hl, h1, h2, h3⟩
  · rintro ⟨hl, h1, h2, h3⟩
    exact ⟨hl, by rwa [e _ le_rfl], by rwa [e _ (by omega)], by rwa [e _ (by omega)]⟩

private theorem filter_large {π ν : Multiset ℕ} {m : ℕ} (hπ : ∀ x ∈ π, m ≤ x)
    (hν : ∀ x ∈ ν, x < m) :
    (π + ν).filter (m ≤ ·) = π ∧ (π + ν).filter (fun x => ¬ m ≤ x) = ν := by
  constructor
  · rw [Multiset.filter_add, Multiset.filter_eq_self.mpr hπ,
      Multiset.filter_eq_nil.mpr (fun x hx => Nat.not_le.mpr (hν x hx)), add_zero]
  · rw [Multiset.filter_add, Multiset.filter_eq_nil.mpr (fun x hx h => h (hπ x hx)),
      Multiset.filter_eq_self.mpr (fun x hx => Nat.not_le.mpr (hν x hx)), zero_add]

open scoped Classical in
/-- Partitions into parts at least `m` with a `0`-fixed hook in column `m`. -/
private noncomputable def large (m a : ℕ) : Finset a.Partition :=
  univ.filter fun π => (∀ x ∈ π.parts, m ≤ x) ∧ ∃ l j, HookData π.parts m l j

/-- Partitions into parts at most `m - 1`. -/
private def small (m k : ℕ) : Finset k.Partition :=
  univ.filter fun ν => ∀ x ∈ ν.parts, x ≤ m - 1

open scoped Classical in
private theorem card_split {n m : ℕ} (hm : 1 ≤ m) :
    (univ.filter fun p : n.Partition => ∃ l j, HookData p.parts m l j).card =
      ∑ a ∈ range (n + 1), (large m a).card * (small m (n - a)).card := by
  rw [card_eq_sum_card_fiberwise (f := fun p : n.Partition => (p.parts.filter (m ≤ ·)).sum)
    (t := range (n + 1))]
  · refine sum_congr rfl fun a ha => ?_
    have han : a ≤ n := Nat.lt_succ_iff.mp (mem_range.mp ha)
    rw [← card_product]
    symm
    refine card_bij (fun q _ => (⟨q.1.parts + q.2.parts, fun hx =>
        (Multiset.mem_add.mp hx).elim (fun h => q.1.parts_pos h) (fun h => q.2.parts_pos h),
        by rw [Multiset.sum_add, q.1.parts_sum, q.2.parts_sum]; omega⟩ : n.Partition))
      ?_ ?_ ?_
    · rintro ⟨π, ν⟩ hq
      obtain ⟨hπ, hν⟩ := mem_product.mp hq
      obtain ⟨-, hge, l, j, hd⟩ := mem_filter.mp hπ
      have hlt : ∀ x ∈ ν.parts, x < m := fun x hx => by
        have := (mem_filter.mp hν).2 x hx
        omega
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, l, j,
        (hookData_add_small hlt).mpr hd⟩, ?_⟩
      change ((π.parts + ν.parts).filter (m ≤ ·)).sum = a
      rw [(filter_large hge hlt).1, π.parts_sum]
    · rintro ⟨π, ν⟩ hq ⟨π', ν'⟩ hq' e
      obtain ⟨hπ, hν⟩ := mem_product.mp hq
      obtain ⟨hπ', hν'⟩ := mem_product.mp hq'
      have hlt : ∀ x ∈ ν.parts, x < m := fun x hx => by
        have := (mem_filter.mp hν).2 x hx
        omega
      have hlt' : ∀ x ∈ ν'.parts, x < m := fun x hx => by
        have := (mem_filter.mp hν').2 x hx
        omega
      have e' : π.parts + ν.parts = π'.parts + ν'.parts := congrArg Nat.Partition.parts e
      have f1 := filter_large (mem_filter.mp hπ).2.1 hlt
      have f2 := filter_large (mem_filter.mp hπ').2.1 hlt'
      rw [e'] at f1
      exact Prod.ext (Nat.Partition.ext (f1.1.symm.trans f2.1))
        (Nat.Partition.ext (f1.2.symm.trans f2.2))
    · intro p hp
      obtain ⟨hp, hpa⟩ := mem_filter.mp hp
      obtain ⟨-, l, j, hd⟩ := mem_filter.mp hp
      have hsplit := Multiset.filter_add_not (m ≤ ·) p.parts
      have hsum := congrArg Multiset.sum hsplit
      rw [Multiset.sum_add, p.parts_sum] at hsum
      change (p.parts.filter (m ≤ ·)).sum = a at hpa
      let π : a.Partition := ⟨p.parts.filter (m ≤ ·),
        fun hx => p.parts_pos (Multiset.mem_of_mem_filter hx), hpa⟩
      let ν : (n - a).Partition := ⟨p.parts.filter (fun x => ¬ m ≤ x),
        fun hx => p.parts_pos (Multiset.mem_of_mem_filter hx), by omega⟩
      have hlt : ∀ x ∈ p.parts.filter (fun x => ¬ m ≤ x), x < m :=
        fun x hx => Nat.lt_of_not_le (Multiset.mem_filter.mp hx).2
      refine ⟨(π, ν), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        fun x hx => Multiset.of_mem_filter hx, l, j, (hookData_add_small hlt).mp ?_⟩,
        mem_filter.mpr ⟨mem_univ _, fun x hx => by
          have := hlt x hx
          omega⟩⟩, Nat.Partition.ext hsplit⟩
      change HookData (p.parts.filter (m ≤ ·) + p.parts.filter (fun x => ¬ m ≤ x)) m l j
      rwa [hsplit]
  · intro p _
    have hsum := congrArg Multiset.sum (Multiset.filter_add_not (m ≤ ·) p.parts)
    rw [Multiset.sum_add, p.parts_sum] at hsum
    refine mem_range.mpr ?_
    dsimp only
    omega

/-! ### Generating functions of boxes and of partitions into small parts -/

/-- Multisets of `r` natural numbers, each at most `w`. -/
private def box (r w : ℕ) : Finset (Multiset ℕ) :=
  ((range (w + 1)).sym r).map ⟨Sym.toMultiset, Sym.coe_injective⟩

private theorem mem_box {r w : ℕ} {M : Multiset ℕ} :
    M ∈ box r w ↔ M.card = r ∧ ∀ x ∈ M, x ≤ w := by
  simp only [box, mem_map, Function.Embedding.coeFn_mk, mem_sym_iff, mem_range]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨Sym.card_coe (s := z), fun x hx => Nat.lt_succ_iff.mp (hz x (Sym.mem_coe.mp hx))⟩
  · rintro ⟨hc, hw⟩
    exact ⟨Sym.mk M hc, fun x hx => Nat.lt_succ_iff.mpr (hw x ((Sym.mem_mk _ _ _).mp hx)), rfl⟩

private theorem sum_sym (r w : ℕ) :
    ∑ z ∈ (range (w + 1)).sym r, (X : ℚ⟦X⟧) ^ (Sym.toMultiset z).sum =
      gaussBinom X (r + w) w := by
  induction r generalizing w with
  | zero =>
      rw [sym_zero, sum_singleton]
      change (X : ℚ⟦X⟧) ^ (0 : Multiset ℕ).sum = _
      simp
  | succ r ihr =>
    induction w with
    | zero =>
      rw [show range (0 + 1) = {0} by ext x; simp, sym_singleton, sum_singleton,
        Sym.coe_replicate, Multiset.sum_replicate]
      simp
    | succ w ihw =>
      have he : (range (w + 2)).sym (r + 1) = (range (w + 1)).sym (r + 1) ∪
          ((range (w + 2)).sym r).image (Sym.cons (w + 1)) := by
        ext z
        simp only [mem_union, mem_image, mem_sym_iff, mem_range]
        constructor
        · intro hz
          by_cases hm : w + 1 ∈ z
          · obtain ⟨u, rfl⟩ := Sym.exists_cons_of_mem hm
            refine Or.inr ⟨u, ?_, rfl⟩
            intro x hx
            exact hz x (Sym.mem_cons_of_mem hx)
          · left
            intro x hx
            have := hz x hx
            have : x ≠ w + 1 := fun e => hm (e ▸ hx)
            omega
        · rintro (hz | ⟨u, hu, rfl⟩)
          · intro x hx
            have := hz x hx
            omega
          · intro x hx
            rcases Sym.mem_cons.mp hx with rfl | hx
            · omega
            · exact hu x hx
      have hd : Disjoint ((range (w + 1)).sym (r + 1))
          (((range (w + 2)).sym r).image (Sym.cons (w + 1))) := by
        apply disjoint_left.mpr
        intro z hz hz'
        obtain ⟨u, _, rfl⟩ := mem_image.mp hz'
        have := mem_range.mp (mem_sym_iff.mp hz _ (Sym.mem_cons_self _ _))
        omega
      rw [he, sum_union hd, sum_image]
      · simp only [Sym.coe_cons, Multiset.sum_cons, pow_add, ← mul_sum, ihr, ihw]
        simpa only [pow_add, show r + (w + 1) = r + 1 + w by omega,
          show r + 1 + (w + 1) = (r + 1 + w) + 1 by omega] using
          (gaussBinom_succ_succ (X : ℚ⟦X⟧) (r + 1 + w) w).symm
      · intro a _ b _ h
        exact (Sym.cons_inj_right _ _ _).mp h

private theorem sum_box (r w : ℕ) :
    ∑ M ∈ box r w, (X : ℚ⟦X⟧) ^ M.sum = gaussBinom X (r + w) w := by
  rw [box, sum_map]
  exact sum_sym r w

/-- Through degree `n`, a width bound of `n` is invisible. -/
private theorem coeff_box_stable (r n : ℕ) (f : ℚ⟦X⟧) :
    coeff n (f * gaussBinom X (r + n) n) = coeff n (f * (qPochFin X r)⁻¹) := by
  let I : Ideal ℚ⟦X⟧ := Ideal.span {(X : ℚ⟦X⟧) ^ (n + 1)}
  let F := Ideal.Quotient.mk I
  have hx : F X ^ (n + 1) = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have htail : F (qPochFin X (r + n)) = F (qPochFin X n) := by
    induction r with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_add, qPochFin_succ, map_mul, ih, map_sub, map_one, map_pow,
        pow_eq_zero_of_le (show n + 1 ≤ i + n + 1 by omega) hx, sub_zero, mul_one]
  have hg := gaussBinom_mul_qPochFin_mul_qPochFin (X : ℚ⟦X⟧) (r + n) n (by omega)
  simp only [Nat.add_sub_cancel] at hg
  have hu (j : ℕ) := PowerSeries.mul_inv_cancel (qPochFin (X : ℚ⟦X⟧) j)
    (by simp [qPochFin, map_prod])
  have he : F (gaussBinom X (r + n) n) = F ((qPochFin X r)⁻¹) := by
    have e := congrArg F hg
    rw [map_mul, map_mul, htail] at e
    have hn := map_mul_eq_one F (hu n)
    have hr := map_mul_eq_one F (hu r)
    apply left_inv_eq_right_inv _ hr
    apply (IsUnit.of_mul_eq_one _ hn).mul_right_cancel
    rwa [one_mul, mul_right_comm]
  have e : F (f * gaussBinom X (r + n) n) = F (f * (qPochFin X r)⁻¹) := by
    rw [map_mul, map_mul, he]
  have hd := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp e)
  simpa only [map_sub, sub_eq_zero] using X_pow_dvd_iff.mp hd n (by omega)

/-- Multisets of parts in `1, …, k`, each occurring at most `n` times. -/
private def smalls (n : ℕ) : ℕ → Finset (Multiset ℕ)
  | 0 => {0}
  | k + 1 => ((range (n + 1)) ×ˢ smalls n k).image
      (fun cp => Multiset.replicate cp.1 (k + 1) + cp.2)

private theorem smalls_bound {n k : ℕ} {c : Multiset ℕ} (hc : c ∈ smalls n k) :
    ∀ x ∈ c, 1 ≤ x ∧ x ≤ k := by
  induction k generalizing c with
  | zero => simp [smalls] at hc; simp [hc]
  | succ k ih =>
    obtain ⟨⟨r, b⟩, h, rfl⟩ := mem_image.mp hc
    have hb := ih (mem_product.mp h).2
    intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · rw [Multiset.eq_of_mem_replicate hx]
      omega
    · have := hb x hx
      omega

private theorem smalls_inj {n k r r' : ℕ} {b b' : Multiset ℕ}
    (hb : b ∈ smalls n k) (hb' : b' ∈ smalls n k)
    (he : Multiset.replicate r (k + 1) + b = Multiset.replicate r' (k + 1) + b') :
    r = r' ∧ b = b' := by
  have hz : b.count (k + 1) = 0 := Multiset.count_eq_zero.mpr
    (fun hx => by have := (smalls_bound hb _ hx).2; omega)
  have hz' : b'.count (k + 1) = 0 := Multiset.count_eq_zero.mpr
    (fun hx => by have := (smalls_bound hb' _ hx).2; omega)
  have e := congrArg (Multiset.count (k + 1)) he
  simp only [Multiset.count_add, Multiset.count_replicate_self, hz, hz', add_zero] at e
  refine ⟨e, ?_⟩
  subst r'
  exact add_left_cancel he

private theorem sum_smalls (n k : ℕ) :
    ∑ c ∈ smalls n k, (X : ℚ⟦X⟧) ^ c.sum =
      ∏ i ∈ range k, ∑ r ∈ range (n + 1), X ^ ((i + 1) * r) := by
  induction k with
  | zero => simp [smalls]
  | succ k ih =>
    rw [smalls, sum_image]
    · simp only [sum_product, Multiset.sum_add, Multiset.sum_replicate, pow_add]
      simp_rw [← mul_sum, ih]
      rw [← sum_mul, prod_range_succ, mul_comm]
      simp [Nat.mul_comm]
    · rintro ⟨r, b⟩ h ⟨r', b'⟩ h' e
      obtain ⟨er, eb⟩ := smalls_inj (mem_product.mp h).2 (mem_product.mp h').2 e
      exact Prod.ext er eb

/-- Through degree `n`, bounding multiplicities by `n` is invisible. -/
private theorem coeff_smalls_stable (n k : ℕ) (f : ℚ⟦X⟧) :
    coeff n (f * ∑ c ∈ smalls n k, X ^ c.sum) = coeff n (f * (qPochFin X k)⁻¹) := by
  let I : Ideal ℚ⟦X⟧ := Ideal.span {(X : ℚ⟦X⟧) ^ (n + 1)}
  let F := Ideal.Quotient.mk I
  have hx : F X ^ (n + 1) = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have factor (i : ℕ) :
      F (∑ r ∈ range (n + 1), (X : ℚ⟦X⟧) ^ ((i + 1) * r)) * F (1 - X ^ (i + 1)) = 1 := by
    rw [map_sum, map_sub, map_one]
    simp_rw [map_pow, pow_mul]
    rw [geom_sum_mul_neg, ← pow_mul,
      pow_eq_zero_of_le (show n + 1 ≤ (i + 1) * (n + 1) by nlinarith) hx]
    simp
  have he : F (∑ c ∈ smalls n k, (X : ℚ⟦X⟧) ^ c.sum) = F ((qPochFin X k)⁻¹) := by
    have hleft : F (∑ c ∈ smalls n k, (X : ℚ⟦X⟧) ^ c.sum) * F (qPochFin X k) = 1 := by
      rw [sum_smalls, qPochFin, map_prod, map_prod, ← prod_mul_distrib]
      simp_rw [factor]
      simp
    have hright := map_mul_eq_one F (PowerSeries.mul_inv_cancel (qPochFin (X : ℚ⟦X⟧) k)
      (by simp [qPochFin, map_prod]))
    exact left_inv_eq_right_inv hleft hright
  have e : F (f * ∑ c ∈ smalls n k, X ^ c.sum) = F (f * (qPochFin X k)⁻¹) := by
    rw [map_mul, map_mul, he]
  have hd := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp e)
  simpa only [map_sub, sub_eq_zero] using X_pow_dvd_iff.mp hd n (by omega)

private theorem mem_smalls (n k : ℕ) (c : Multiset ℕ)
    (hc : ∀ x ∈ c, 1 ≤ x ∧ x ≤ k) (hn : ∀ x, c.count x ≤ n) : c ∈ smalls n k := by
  induction k generalizing c with
  | zero =>
    have e : c = 0 := Multiset.eq_zero_iff_forall_notMem.mpr
      (fun x hx => by have := hc x hx; omega)
    simp [smalls, e]
  | succ k ih =>
    let b := c.filter (· ≤ k)
    have hb : b ∈ smalls n k := ih b
      (fun x hx => ⟨(hc x (Multiset.mem_of_mem_filter hx)).1, (Multiset.mem_filter.mp hx).2⟩)
      (fun x => (Multiset.count_le_of_le x (Multiset.filter_le _ _)).trans (hn x))
    have he : c = Multiset.replicate (c.count (k + 1)) (k + 1) + b := by
      rw [← Multiset.filter_eq']
      have hfilter : c.filter (fun x => x = k + 1) = c.filter (fun x => ¬ x ≤ k) := by
        apply Multiset.filter_congr
        intro x hx
        have := hc x hx
        omega
      rw [hfilter, add_comm]
      exact (Multiset.filter_add_not (· ≤ k) c).symm
    rw [smalls]
    exact mem_image.mpr ⟨(c.count (k + 1), b),
      mem_product.mpr ⟨mem_range.mpr (by have := hn (k + 1); omega), hb⟩, he.symm⟩

/-! ### Cutting a multiset at one value -/

private theorem split3 (M : Multiset ℕ) (K : ℕ) :
    M = M.filter (K + 1 ≤ ·) + Multiset.replicate (M.count K) K +
      M.filter (fun x => ¬ K ≤ x) := by
  ext y
  simp only [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
  by_cases h1 : K + 1 ≤ y
  · simp [h1, show K ≠ y by omega, show K ≤ y by omega]
  · by_cases h2 : K ≤ y
    · have : y = K := by omega
      subst this
      simp
    · simp [h1, h2, show K ≠ y by omega]

private theorem eq_of_filter_eq {A B : Multiset ℕ} {p : ℕ → Prop} [DecidablePred p] {c : ℕ}
    (hcard : A.card = B.card) (hf : A.filter p = B.filter p)
    (hA : ∀ x ∈ A, ¬ p x → x = c) (hB : ∀ x ∈ B, ¬ p x → x = c) : A = B := by
  rw [← Multiset.filter_add_not p A, ← Multiset.filter_add_not p B, hf]
  congr 1
  have h1 := congrArg Multiset.card (Multiset.filter_add_not p A)
  have h2 := congrArg Multiset.card (Multiset.filter_add_not p B)
  rw [Multiset.card_add] at h1 h2
  rw [hf] at h1
  rw [Multiset.eq_replicate.mpr ⟨rfl, fun x hx =>
      hA x (Multiset.mem_of_mem_filter hx) (Multiset.mem_filter.mp hx).2⟩,
    Multiset.eq_replicate.mpr ⟨rfl, fun x hx =>
      hB x (Multiset.mem_of_mem_filter hx) (Multiset.mem_filter.mp hx).2⟩]
  congr 1
  omega

/-! ### Cutting at the hook row -/

private abbrev Shape := Σ _ : ℕ × ℕ, Multiset ℕ × Multiset ℕ

private theorem card_eq_coeff {α β : Type*} (s : Finset α) (w : α → ℕ) (T : Finset β) (a : ℕ)
    (h : (s.filter (fun t => a = w t)).card = T.card) :
    (T.card : ℚ) = coeff a (∑ t ∈ s, (X : ℚ⟦X⟧) ^ w t) := by
  rw [← h, map_sum]
  simpa only [coeff_X_pow] using (sum_boole (R := ℚ) (fun t => a = w t) s).symm

/-- A hook row `l + j` with part `l + m - 1`: the rows above it, less `l + m - 1`, and the
`j` rows below it in column `m`, less `m`. -/
private def shapesL (a : ℕ) : Finset Shape :=
  (Icc 1 a ×ˢ range (a + 1)).sigma fun lj => box (lj.1 + lj.2 - 1) a ×ˢ box lj.2 (lj.1 - 1)

private def assembleL (m : ℕ) (t : Shape) : Multiset ℕ :=
  t.2.1.map (· + (t.1.1 + m - 1)) + {t.1.1 + m - 1} + t.2.2.map (· + m)

private theorem mem_shapesL {a l j : ℕ} {R B : Multiset ℕ} :
    (⟨(l, j), (R, B)⟩ : Shape) ∈ shapesL a ↔
      ((1 ≤ l ∧ l ≤ a) ∧ j < a + 1) ∧ (R.card = l + j - 1 ∧ ∀ x ∈ R, x ≤ a) ∧
        (B.card = j ∧ ∀ x ∈ B, x ≤ l - 1) := by
  simp only [shapesL, mem_sigma, mem_product, mem_Icc, mem_range, mem_box]

private theorem sum_assembleL (m : ℕ) {l j : ℕ} (hl : 1 ≤ l) {R B : Multiset ℕ}
    (hR : R.card = l + j - 1) (hB : B.card = j) :
    (assembleL m ⟨(l, j), (R, B)⟩).sum = (l + j) * (l + m - 1) + j * m + R.sum + B.sum := by
  simp only [assembleL, Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_map_add,
    Multiset.map_id', Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, hR, hB]
  obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  rw [show l + 1 + j - 1 = l + j by omega, show l + 1 + m - 1 = l + m by omega]
  ring

private theorem hookData_assembleL {m l j : ℕ} (hl : 1 ≤ l) {R B : Multiset ℕ}
    (hR : R.card = l + j - 1) (hB : B.card = j) (hBw : ∀ x ∈ B, x ≤ l - 1) :
    HookData (assembleL m ⟨(l, j), (R, B)⟩) m l j := by
  have hRge (y : ℕ) (hy : y ≤ l + m - 1) : ∀ x ∈ R.map (· + (l + m - 1)), y ≤ x := by
    intro x hx
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.mp hx
    omega
  have hBlt : ∀ x ∈ B.map (· + m), x < l + m := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
    have := hBw z hz
    omega
  have hBge : ∀ x ∈ B.map (· + m), m ≤ x := by
    intro x hx
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.mp hx
    omega
  have hsing : ∀ x ∈ ({l + m - 1} : Multiset ℕ), x = l + m - 1 :=
    fun x hx => Multiset.mem_singleton.mp hx
  have c1 : cnt (R.map (· + (l + m - 1))) m = l + j - 1 := by
    rw [cnt_of_ge (hRge m (by omega)), Multiset.card_map, hR]
  have c2 : cnt {l + m - 1} m = 1 := by
    rw [cnt_of_ge (fun x hx => by rw [hsing x hx]; omega), Multiset.card_singleton]
  have c3 : cnt (B.map (· + m)) m = j := by rw [cnt_of_ge hBge, Multiset.card_map, hB]
  have d1 : cnt (R.map (· + (l + m - 1))) (l + m) ≤ l + j - 1 := by
    have := cnt_le_card (R.map (· + (l + m - 1))) (l + m)
    rwa [Multiset.card_map, hR] at this
  have d2 : cnt {l + m - 1} (l + m) = 0 :=
    cnt_of_lt (fun x hx => by rw [hsing x hx]; omega)
  have d3 : cnt (B.map (· + m)) (l + m) = 0 := cnt_of_lt hBlt
  have e1 : cnt (R.map (· + (l + m - 1))) (l + m - 1) = l + j - 1 := by
    rw [cnt_of_ge (hRge _ le_rfl), Multiset.card_map, hR]
  have e2 : cnt {l + m - 1} (l + m - 1) = 1 := by
    rw [cnt_of_ge (fun x hx => by rw [hsing x hx]), Multiset.card_singleton]
  refine ⟨hl, ?_, ?_, ?_⟩ <;> dsimp only [assembleL] <;> rw [cnt_add, cnt_add] <;> omega

private theorem hookData_unique {M : Multiset ℕ} {m l j l' j' : ℕ} (h : HookData M m l j)
    (h' : HookData M m l' j') : l = l' ∧ j = j' := by
  obtain ⟨hl, hc, hlt, hle⟩ := h
  obtain ⟨hl', hc', hlt', hle'⟩ := h'
  rcases lt_trichotomy l l' with hll | rfl | hll
  · have := cnt_antitone M (show l + m ≤ l' + m - 1 by omega)
    omega
  · omega
  · have := cnt_antitone M (show l' + m ≤ l + m - 1 by omega)
    omega

private theorem filter_assembleL_hi {m l j : ℕ} (hl : 1 ≤ l) {R B : Multiset ℕ}
    (hBw : ∀ x ∈ B, x ≤ l - 1) :
    (assembleL m ⟨(l, j), (R, B)⟩).filter (l + m - 1 < ·) =
      (R.filter (0 < ·)).map (· + (l + m - 1)) := by
  have hB0 : (B.map (· + m)).filter (l + m - 1 < ·) = 0 := by
    refine Multiset.filter_eq_nil.mpr fun x hx => ?_
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
    have := hBw z hz
    omega
  have hK0 : ({l + m - 1} : Multiset ℕ).filter (l + m - 1 < ·) = 0 :=
    Multiset.filter_eq_nil.mpr fun x hx => by rw [Multiset.mem_singleton.mp hx]; omega
  dsimp only [assembleL]
  rw [Multiset.filter_add, Multiset.filter_add, hB0, hK0, add_zero, add_zero,
    Multiset.filter_map]
  congr 1
  apply Multiset.filter_congr
  intro x _
  simp only [Function.comp_apply]
  omega

private theorem filter_assembleL_lo {m l j : ℕ} (hl : 1 ≤ l) {R B : Multiset ℕ} :
    (assembleL m ⟨(l, j), (R, B)⟩).filter (· < l + m - 1) =
      (B.filter (· < l - 1)).map (· + m) := by
  have hR0 : (R.map (· + (l + m - 1))).filter (· < l + m - 1) = 0 := by
    refine Multiset.filter_eq_nil.mpr fun x hx => ?_
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.mp hx
    omega
  have hK0 : ({l + m - 1} : Multiset ℕ).filter (· < l + m - 1) = 0 :=
    Multiset.filter_eq_nil.mpr fun x hx => by rw [Multiset.mem_singleton.mp hx]; omega
  dsimp only [assembleL]
  rw [Multiset.filter_add, Multiset.filter_add, hR0, hK0, zero_add, zero_add,
    Multiset.filter_map]
  congr 1
  apply Multiset.filter_congr
  intro x _
  simp only [Function.comp_apply]
  omega

private theorem assembleL_inj {m l j : ℕ} (hl : 1 ≤ l) {R B R' B' : Multiset ℕ}
    (hR : R.card = l + j - 1) (hB : B.card = j) (hBw : ∀ x ∈ B, x ≤ l - 1)
    (hR' : R'.card = l + j - 1) (hB' : B'.card = j) (hBw' : ∀ x ∈ B', x ≤ l - 1)
    (e : assembleL m ⟨(l, j), (R, B)⟩ = assembleL m ⟨(l, j), (R', B')⟩) : R = R' ∧ B = B' := by
  have hi := congrArg (Multiset.filter (l + m - 1 < ·)) e
  have hlo := congrArg (Multiset.filter (· < l + m - 1)) e
  rw [filter_assembleL_hi hl hBw, filter_assembleL_hi hl hBw'] at hi
  rw [filter_assembleL_lo hl, filter_assembleL_lo hl] at hlo
  constructor
  · exact eq_of_filter_eq (c := 0) (hR.trans hR'.symm)
      (Multiset.map_injective (add_left_injective _) hi) (fun x _ h => by omega)
      (fun x _ h => by omega)
  · exact eq_of_filter_eq (c := l - 1) (hB.trans hB'.symm)
      (Multiset.map_injective (add_left_injective _) hlo)
      (fun x hx h => by have := hBw x hx; omega) (fun x hx h => by have := hBw' x hx; omega)

private theorem assembleL_pos {m a : ℕ} (hm : 1 ≤ m) {t : Shape} (ht : t ∈ shapesL a) :
    ∀ x ∈ assembleL m t, 0 < x := by
  obtain ⟨⟨l, j⟩, R, B⟩ := t
  have hl := (mem_shapesL.mp ht).1.1.1
  intro x hx
  simp only [assembleL, Multiset.mem_add, Multiset.mem_map, Multiset.mem_singleton] at hx
  rcases hx with (⟨z, -, rfl⟩ | rfl) | ⟨z, -, rfl⟩ <;> omega

private theorem exists_shapeL {m a : ℕ} (hm : 1 ≤ m) (π : a.Partition)
    (hge : ∀ x ∈ π.parts, m ≤ x) {l j : ℕ} (hd : HookData π.parts m l j) :
    ∃ t ∈ shapesL a, assembleL m t = π.parts := by
  obtain ⟨hl, hc, hlt, hle⟩ := hd
  have hK : l + m - 1 + 1 = l + m := by omega
  have hsplit := split3 π.parts (l + m - 1)
  rw [hK] at hsplit
  set F := π.parts.filter (l + m ≤ ·) with hF
  set G := π.parts.filter (fun x => ¬ l + m - 1 ≤ x) with hG
  have hFc : F.card = cnt π.parts (l + m) := rfl
  have hcard : π.parts.card = l + 2 * j := by rw [← hc, cnt_of_ge hge]
  have hGc : π.parts.card = cnt π.parts (l + m - 1) + G.card := by
    rw [cnt, ← Multiset.card_add, Multiset.filter_add_not]
  have hcount : π.parts.card = F.card + π.parts.count (l + m - 1) + G.card := by
    conv_lhs => rw [hsplit]
    simp only [Multiset.card_add, Multiset.card_replicate]
  have hla : l ≤ a := by
    obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp
      (show 0 < (π.parts.filter (l + m - 1 ≤ ·)).card by unfold cnt at hle; omega)
    have := Nat.Partition.le_of_mem_parts (Multiset.mem_of_mem_filter hx)
    have := (Multiset.mem_filter.mp hx).2
    omega
  have hja := card_parts_le π
  let R := F.map (· - (l + m - 1)) + Multiset.replicate (l + j - 1 - F.card) 0
  let B := Multiset.replicate (j - G.card) (l - 1) + G.map (· - m)
  have hRc : R.card = l + j - 1 := by
    simp only [R, Multiset.card_add, Multiset.card_map, Multiset.card_replicate]
    omega
  have hBc : B.card = j := by
    simp only [B, Multiset.card_add, Multiset.card_map, Multiset.card_replicate]
    omega
  refine ⟨⟨(l, j), (R, B)⟩, mem_shapesL.mpr ⟨⟨⟨hl, hla⟩, by omega⟩, ⟨hRc, ?_⟩, ⟨hBc, ?_⟩⟩, ?_⟩
  · intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
      have := Nat.Partition.le_of_mem_parts (Multiset.mem_of_mem_filter hy)
      omega
    · rw [Multiset.eq_of_mem_replicate hx]
      omega
  · intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · rw [Multiset.eq_of_mem_replicate hx]
    · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
      have := (Multiset.mem_filter.mp hy).2
      omega
  · have hRmap : R.map (· + (l + m - 1)) =
        F + Multiset.replicate (l + j - 1 - F.card) (l + m - 1) := by
      simp only [R, Multiset.map_add, Multiset.map_map, Multiset.map_replicate,
        Function.comp_apply, zero_add]
      congr 1
      conv_rhs => rw [← Multiset.map_id F]
      apply Multiset.map_congr rfl
      intro y hy
      have := (Multiset.mem_filter.mp hy).2
      simp only [id]
      omega
    have hBmap : B.map (· + m) =
        Multiset.replicate (j - G.card) (l + m - 1) + G := by
      simp only [B, Multiset.map_add, Multiset.map_map, Multiset.map_replicate,
        Function.comp_apply]
      rw [show l - 1 + m = l + m - 1 by omega]
      congr 1
      conv_rhs => rw [← Multiset.map_id G]
      apply Multiset.map_congr rfl
      intro y hy
      have := hge y (Multiset.mem_of_mem_filter hy)
      simp only [id]
      omega
    have hc' : π.parts.count (l + m - 1) = (l + j - 1 - F.card) + 1 + (j - G.card) := by
      omega
    change R.map (· + (l + m - 1)) + {l + m - 1} + B.map (· + m) = π.parts
    rw [hRmap, hBmap]
    conv_rhs => rw [hsplit, hc', Multiset.replicate_add, Multiset.replicate_add,
      Multiset.replicate_one]
    abel

open scoped Classical in
private theorem card_large {m : ℕ} (hm : 1 ≤ m) (a : ℕ) :
    ((large m a).card : ℚ) = coeff a (∑ t ∈ shapesL a, (X : ℚ⟦X⟧) ^ (assembleL m t).sum) := by
  apply card_eq_coeff
  refine card_bij (fun t ht => (⟨assembleL m t, fun hx =>
      assembleL_pos hm (mem_filter.mp ht).1 _ hx, (mem_filter.mp ht).2.symm⟩ : a.Partition))
    ?_ ?_ ?_
  · rintro ⟨⟨l, j⟩, R, B⟩ ht
    obtain ⟨⟨⟨hl, -⟩, -⟩, ⟨hR, -⟩, ⟨hB, hBw⟩⟩ := mem_shapesL.mp (mem_filter.mp ht).1
    refine mem_filter.mpr ⟨mem_univ _, ?_, l, j, hookData_assembleL hl hR hB hBw⟩
    intro x hx
    change x ∈ assembleL m ⟨(l, j), (R, B)⟩ at hx
    simp only [assembleL, Multiset.mem_add, Multiset.mem_map, Multiset.mem_singleton] at hx
    rcases hx with (⟨z, -, rfl⟩ | rfl) | ⟨z, -, rfl⟩ <;> omega
  · rintro ⟨⟨l, j⟩, R, B⟩ ht ⟨⟨l', j'⟩, R', B'⟩ ht' e
    obtain ⟨⟨⟨hl, -⟩, -⟩, ⟨hR, -⟩, ⟨hB, hBw⟩⟩ := mem_shapesL.mp (mem_filter.mp ht).1
    obtain ⟨⟨⟨hl', -⟩, -⟩, ⟨hR', -⟩, ⟨hB', hBw'⟩⟩ := mem_shapesL.mp (mem_filter.mp ht').1
    have e' : assembleL m ⟨(l, j), (R, B)⟩ = assembleL m ⟨(l', j'), (R', B')⟩ :=
      congrArg Nat.Partition.parts e
    obtain ⟨rfl, rfl⟩ := hookData_unique (hookData_assembleL hl hR hB hBw)
      (e' ▸ hookData_assembleL hl' hR' hB' hBw')
    obtain ⟨rfl, rfl⟩ := assembleL_inj hl hR hB hBw hR' hB' hBw' e'
    rfl
  · intro π hπ
    obtain ⟨-, hge, l, j, hd⟩ := mem_filter.mp hπ
    obtain ⟨t, ht, he⟩ := exists_shapeL hm π hge hd
    refine ⟨t, mem_filter.mpr ⟨ht, by rw [he, π.parts_sum]⟩, Nat.Partition.ext he⟩

private theorem weighted_shapesL (m a : ℕ) :
    ∑ t ∈ shapesL a, (X : ℚ⟦X⟧) ^ (assembleL m t).sum =
      ∑ lj ∈ Icc 1 a ×ˢ range (a + 1), X ^ ((lj.1 + lj.2) * (lj.1 + m - 1) + lj.2 * m) *
        gaussBinom X (lj.1 + lj.2 - 1 + a) a * gaussBinom X (lj.2 + (lj.1 - 1)) (lj.1 - 1) := by
  rw [shapesL, sum_sigma]
  refine sum_congr rfl fun lj hlj => ?_
  obtain ⟨l, j⟩ := lj
  have hl : 1 ≤ l := (mem_Icc.mp (mem_product.mp hlj).1).1
  rw [← sum_box (l + j - 1) a, ← sum_box j (l - 1), mul_assoc, sum_mul_sum, mul_sum,
    sum_product]
  refine sum_congr rfl fun R hR => ?_
  rw [mul_sum]
  refine sum_congr rfl fun B hB => ?_
  rw [sum_assembleL m hl (mem_box.mp hR).1 (mem_box.mp hB).1]
  simp only [pow_add]
  ring

/-! ### Cutting at the parts equal to `L` -/

/-- The parts above `L`, less `L + 2m - 1`, and the parts below `L`. -/
private def shapesR (a : ℕ) : Finset Shape :=
  (Icc 1 a ×ˢ range (a + 1)).sigma fun lj => box lj.2 a ×ˢ smalls a (lj.1 - 1)

private def assembleR (m : ℕ) (t : Shape) : Multiset ℕ :=
  t.2.1.map (· + (t.1.1 + 2 * m - 1)) + Multiset.replicate (t.1.1 + m - 1) t.1.1 + t.2.2

private theorem mem_shapesR {a l j : ℕ} {D C : Multiset ℕ} :
    (⟨(l, j), (D, C)⟩ : Shape) ∈ shapesR a ↔
      ((1 ≤ l ∧ l ≤ a) ∧ j < a + 1) ∧ (D.card = j ∧ ∀ x ∈ D, x ≤ a) ∧ C ∈ smalls a (l - 1) := by
  simp only [shapesR, mem_sigma, mem_product, mem_Icc, mem_range, mem_box]

private theorem sum_assembleR (m : ℕ) {l j : ℕ} {D C : Multiset ℕ} (hD : D.card = j) :
    (assembleR m ⟨(l, j), (D, C)⟩).sum =
      j * (l + 2 * m - 1) + l * (l + m - 1) + D.sum + C.sum := by
  simp only [assembleR, Multiset.sum_add, Multiset.sum_map_add, Multiset.map_id',
    Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, hD]
  ring

/-- The pairs `(μ, L)` of a partition `μ` of `a` and a part `L` occurring exactly `L + m - 1`
times with none of `L + 1, …, L + 2m - 2` a part. -/
private def pairs (m a : ℕ) : Finset (Σ _ : a.Partition, ℕ) :=
  univ.sigma fun μ => μ.parts.toFinset.filter (fun L => μ.parts.count L = L + m - 1 ∧
    Disjoint (Icc (L + 1) (L + 2 * m - 2)) μ.parts.toFinset)

private theorem assembleR_mem {m l a j : ℕ} {D C : Multiset ℕ}
    (hC : C ∈ smalls a (l - 1)) {x : ℕ} (hx : x ∈ assembleR m ⟨(l, j), (D, C)⟩) :
    l + 2 * m - 1 ≤ x ∨ x = l ∨ (1 ≤ x ∧ x ≤ l - 1) := by
  dsimp only [assembleR] at hx
  rcases Multiset.mem_add.mp hx with hx | hx
  · rcases Multiset.mem_add.mp hx with hx | hx
    · obtain ⟨z, -, rfl⟩ := Multiset.mem_map.mp hx
      omega
    · exact Or.inr (Or.inl (Multiset.eq_of_mem_replicate hx))
  · exact Or.inr (Or.inr (smalls_bound hC x hx))

private theorem card_pairs {m : ℕ} (hm : 1 ≤ m) (a : ℕ) :
    ((pairs m a).card : ℚ) = coeff a (∑ t ∈ shapesR a, (X : ℚ⟦X⟧) ^ (assembleR m t).sum) := by
  apply card_eq_coeff
  have hpos {t : Shape} (ht : t ∈ shapesR a) : ∀ x ∈ assembleR m t, 0 < x := by
    obtain ⟨⟨l, j⟩, D, C⟩ := t
    obtain ⟨⟨⟨hl, -⟩, -⟩, -, hC⟩ := mem_shapesR.mp ht
    intro x hx
    rcases assembleR_mem hC hx with h | h | h <;> omega
  refine card_bij (fun t ht => (⟨⟨assembleR m t, fun hx => hpos (mem_filter.mp ht).1 _ hx,
      (mem_filter.mp ht).2.symm⟩, t.1.1⟩ : Σ _ : a.Partition, ℕ)) ?_ ?_ ?_
  · rintro ⟨⟨l, j⟩, D, C⟩ ht
    obtain ⟨⟨⟨hl, -⟩, -⟩, -, hC⟩ := mem_shapesR.mp (mem_filter.mp ht).1
    have hlmem : l ∈ assembleR m ⟨(l, j), (D, C)⟩ := by
      dsimp only [assembleR]
      exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr
        (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))))
    refine mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hlmem, ?_, ?_⟩⟩
    · change (assembleR m ⟨(l, j), (D, C)⟩).count l = l + m - 1
      dsimp only [assembleR]
      rw [Multiset.count_add, Multiset.count_add, Multiset.count_replicate_self,
        Multiset.count_eq_zero.mpr, Multiset.count_eq_zero.mpr]
      · omega
      · intro h
        have := (smalls_bound hC l h).2
        omega
      · intro h
        obtain ⟨z, -, hz⟩ := Multiset.mem_map.mp h
        omega
    · refine disjoint_left.mpr fun y hy hy' => ?_
      have hy' : y ∈ assembleR m ⟨(l, j), (D, C)⟩ := Multiset.mem_toFinset.mp hy'
      dsimp only at hy
      have := mem_Icc.mp hy
      rcases assembleR_mem hC hy' with h | h | h <;> omega
  · rintro ⟨⟨l, j⟩, D, C⟩ ht ⟨⟨l', j'⟩, D', C'⟩ ht' e
    obtain ⟨⟨⟨hl, -⟩, -⟩, ⟨hD, -⟩, hC⟩ := mem_shapesR.mp (mem_filter.mp ht).1
    obtain ⟨⟨⟨hl', -⟩, -⟩, ⟨hD', -⟩, hC'⟩ := mem_shapesR.mp (mem_filter.mp ht').1
    obtain ⟨e1, e2⟩ := Sigma.mk.inj_iff.mp e
    have e2 : l = l' := eq_of_heq e2
    subst e2
    have e' : assembleR m ⟨(l, j), (D, C)⟩ = assembleR m ⟨(l, j'), (D', C')⟩ :=
      congrArg Nat.Partition.parts e1
    have hhi (D C : Multiset ℕ) (j : ℕ) (hC : C ∈ smalls a (l - 1)) :
        (assembleR m ⟨(l, j), (D, C)⟩).filter (l + 1 ≤ ·) = D.map (· + (l + 2 * m - 1)) := by
      have h1 : (D.map (· + (l + 2 * m - 1))).filter (l + 1 ≤ ·) =
          D.map (· + (l + 2 * m - 1)) := by
        refine Multiset.filter_eq_self.mpr fun x hx => ?_
        obtain ⟨z, -, rfl⟩ := Multiset.mem_map.mp hx
        omega
      have h2 : (Multiset.replicate (l + m - 1) l).filter (l + 1 ≤ ·) = 0 := by
        refine Multiset.filter_eq_nil.mpr fun x hx => ?_
        rw [Multiset.eq_of_mem_replicate hx]
        omega
      have h3 : C.filter (l + 1 ≤ ·) = 0 := by
        refine Multiset.filter_eq_nil.mpr fun x hx => ?_
        have := (smalls_bound hC x hx).2
        omega
      dsimp only [assembleR]
      rw [Multiset.filter_add, Multiset.filter_add, h1, h2, h3, add_zero, add_zero]
    have hlo (D C : Multiset ℕ) (j : ℕ) (hC : C ∈ smalls a (l - 1)) :
        (assembleR m ⟨(l, j), (D, C)⟩).filter (fun x => ¬ l ≤ x) = C := by
      have h1 : (D.map (· + (l + 2 * m - 1))).filter (fun x => ¬ l ≤ x) = 0 := by
        refine Multiset.filter_eq_nil.mpr fun x hx => ?_
        obtain ⟨z, -, rfl⟩ := Multiset.mem_map.mp hx
        omega
      have h2 : (Multiset.replicate (l + m - 1) l).filter (fun x => ¬ l ≤ x) = 0 := by
        refine Multiset.filter_eq_nil.mpr fun x hx => ?_
        rw [Multiset.eq_of_mem_replicate hx]
        omega
      have h3 : C.filter (fun x => ¬ l ≤ x) = C := by
        refine Multiset.filter_eq_self.mpr fun x hx => ?_
        have := (smalls_bound hC x hx).2
        omega
      dsimp only [assembleR]
      rw [Multiset.filter_add, Multiset.filter_add, h1, h2, h3, zero_add, zero_add]
    have hDD : D = D' := Multiset.map_injective (add_left_injective _)
      ((hhi D C j hC).symm.trans ((congrArg (Multiset.filter (l + 1 ≤ ·)) e').trans
        (hhi D' C' j' hC')))
    have hCC : C = C' := (hlo D C j hC).symm.trans
      ((congrArg (Multiset.filter (fun x => ¬ l ≤ x)) e').trans (hlo D' C' j' hC'))
    subst hDD hCC
    obtain rfl : j = j' := hD.symm.trans hD'
    rfl
  · rintro ⟨μ, L⟩ hμ
    obtain ⟨-, hL⟩ := mem_sigma.mp hμ
    obtain ⟨hLmem, hcount, hgap⟩ := mem_filter.mp hL
    have hLmem : L ∈ μ.parts := Multiset.mem_toFinset.mp hLmem
    have hL1 : 1 ≤ L := μ.parts_pos hLmem
    have hLa : L ≤ a := Nat.Partition.le_of_mem_parts hLmem
    have hcard := card_parts_le μ
    let U := μ.parts.filter (L + 1 ≤ ·)
    let C := μ.parts.filter (fun x => ¬ L ≤ x)
    have hU : ∀ x ∈ U, L + 2 * m - 1 ≤ x := by
      intro x hx
      have hxL := (Multiset.mem_filter.mp hx).2
      have hx' : x ∉ Icc (L + 1) (L + 2 * m - 2) := fun h =>
        disjoint_left.mp hgap h (Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_filter hx))
      rw [mem_Icc] at hx'
      omega
    have hUc : U.card ≤ μ.parts.card := Multiset.card_le_card (Multiset.filter_le _ _)
    have hC : C ∈ smalls a (L - 1) := by
      apply mem_smalls
      · intro x hx
        have := (Multiset.mem_filter.mp hx).2
        have := μ.parts_pos (Multiset.mem_of_mem_filter hx)
        omega
      · intro x
        exact (Multiset.count_le_of_le x (Multiset.filter_le _ _)).trans
          ((Multiset.count_le_card x μ.parts).trans hcard)
    have hasm : assembleR m ⟨(L, U.card), (U.map (· - (L + 2 * m - 1)), C)⟩ = μ.parts := by
      dsimp only [assembleR]
      rw [Multiset.map_map]
      have hUmap : U.map ((· + (L + 2 * m - 1)) ∘ (· - (L + 2 * m - 1))) = U := by
        conv_rhs => rw [← Multiset.map_id U]
        apply Multiset.map_congr rfl
        intro y hy
        have := hU y hy
        simp only [Function.comp_apply, id]
        omega
      rw [hUmap, ← hcount]
      exact (split3 μ.parts L).symm
    refine ⟨⟨(L, U.card), (U.map (· - (L + 2 * m - 1)), C)⟩, mem_filter.mpr
      ⟨mem_shapesR.mpr ⟨⟨⟨hL1, hLa⟩, by omega⟩, ⟨Multiset.card_map _ _, ?_⟩, hC⟩, ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
      have := Nat.Partition.le_of_mem_parts (Multiset.mem_of_mem_filter hy)
      omega
    · rw [hasm, μ.parts_sum]
    · exact Sigma.mk.inj_iff.mpr ⟨Nat.Partition.ext hasm, HEq.rfl⟩

private theorem weighted_shapesR (m a : ℕ) :
    ∑ t ∈ shapesR a, (X : ℚ⟦X⟧) ^ (assembleR m t).sum =
      ∑ lj ∈ Icc 1 a ×ˢ range (a + 1),
        X ^ (lj.2 * (lj.1 + 2 * m - 1) + lj.1 * (lj.1 + m - 1)) * gaussBinom X (lj.2 + a) a *
          ∑ c ∈ smalls a (lj.1 - 1), X ^ c.sum := by
  rw [shapesR, sum_sigma]
  refine sum_congr rfl fun lj _ => ?_
  obtain ⟨l, j⟩ := lj
  rw [← sum_box j a, mul_assoc, sum_mul_sum, mul_sum, sum_product]
  refine sum_congr rfl fun D hD => ?_
  rw [mul_sum]
  refine sum_congr rfl fun C _ => ?_
  rw [sum_assembleR m (mem_box.mp hD).1]
  simp only [pow_add]
  ring

/-! ### The two generating functions agree -/

private theorem term_eq {m : ℕ} (hm : 1 ≤ m) (a l j : ℕ) (hl : 1 ≤ l) :
    coeff a ((X : ℚ⟦X⟧) ^ ((l + j) * (l + m - 1) + j * m) * gaussBinom X (l + j - 1 + a) a *
        gaussBinom X (j + (l - 1)) (l - 1)) =
      coeff a ((X : ℚ⟦X⟧) ^ (j * (l + 2 * m - 1) + l * (l + m - 1)) * gaussBinom X (j + a) a *
        ∑ c ∈ smalls a (l - 1), X ^ c.sum) := by
  have hE : (l + j) * (l + m - 1) + j * m = j * (l + 2 * m - 1) + l * (l + m - 1) := by
    obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [show l + 1 + (m + 1) - 1 = l + m + 1 by omega,
      show l + 1 + 2 * (m + 1) - 1 = l + 2 * m + 2 by omega]
    ring
  have hne (k : ℕ) : qPochFin (X : ℚ⟦X⟧) k ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp [qPochFin, map_prod] at this
  have hinv (k : ℕ) : (qPochFin (X : ℚ⟦X⟧) k)⁻¹ * qPochFin X k = 1 :=
    PowerSeries.inv_mul_cancel _ (by simp [qPochFin, map_prod])
  have hg := gaussBinom_mul_qPochFin_mul_qPochFin (X : ℚ⟦X⟧) (j + (l - 1)) (l - 1) (by omega)
  rw [Nat.add_sub_cancel] at hg
  have hT : l + j - 1 = j + (l - 1) := by omega
  have key : gaussBinom (X : ℚ⟦X⟧) (j + (l - 1)) (l - 1) * (qPochFin X (l + j - 1))⁻¹ =
      (qPochFin X j)⁻¹ * (qPochFin X (l - 1))⁻¹ := by
    rw [hT]
    apply mul_right_cancel₀ (hne (j + (l - 1)))
    rw [mul_assoc, hinv, mul_one]
    conv_rhs => rw [← hg]
    calc gaussBinom (X : ℚ⟦X⟧) (j + (l - 1)) (l - 1)
        = gaussBinom X (j + (l - 1)) (l - 1) * ((qPochFin X (l - 1))⁻¹ * qPochFin X (l - 1)) *
            ((qPochFin X j)⁻¹ * qPochFin X j) := by rw [hinv, hinv, mul_one, mul_one]
      _ = _ := by ring
  rw [hE]
  calc coeff a ((X : ℚ⟦X⟧) ^ (j * (l + 2 * m - 1) + l * (l + m - 1)) *
        gaussBinom X (l + j - 1 + a) a * gaussBinom X (j + (l - 1)) (l - 1))
      = coeff a ((X ^ (j * (l + 2 * m - 1) + l * (l + m - 1)) *
          gaussBinom X (j + (l - 1)) (l - 1)) * gaussBinom X (l + j - 1 + a) a) := by
        rw [mul_right_comm]
    _ = coeff a ((X ^ (j * (l + 2 * m - 1) + l * (l + m - 1)) *
          gaussBinom X (j + (l - 1)) (l - 1)) * (qPochFin X (l + j - 1))⁻¹) :=
        coeff_box_stable _ _ _
    _ = coeff a ((X ^ (j * (l + 2 * m - 1) + l * (l + m - 1)) * (qPochFin X j)⁻¹) *
          (qPochFin X (l - 1))⁻¹) := by rw [mul_assoc, key, mul_assoc]
    _ = coeff a ((X ^ (j * (l + 2 * m - 1) + l * (l + m - 1)) * (qPochFin X j)⁻¹) *
          ∑ c ∈ smalls a (l - 1), X ^ c.sum) := (coeff_smalls_stable _ _ _).symm
    _ = coeff a ((X ^ (j * (l + 2 * m - 1) + l * (l + m - 1)) *
          ∑ c ∈ smalls a (l - 1), X ^ c.sum) * (qPochFin X j)⁻¹) := by rw [mul_right_comm]
    _ = coeff a ((X ^ (j * (l + 2 * m - 1) + l * (l + m - 1)) *
          ∑ c ∈ smalls a (l - 1), X ^ c.sum) * gaussBinom X (j + a) a) :=
        (coeff_box_stable _ _ _).symm
    _ = _ := by rw [mul_right_comm]

private theorem core {m : ℕ} (hm : 1 ≤ m) (a : ℕ) :
    (large m a).card = ∑ μ : a.Partition,
      (μ.parts.toFinset.filter (fun L => μ.parts.count L = L + m - 1 ∧
        Disjoint (Icc (L + 1) (L + 2 * m - 2)) μ.parts.toFinset)).card := by
  rw [← card_sigma]
  change (large m a).card = (pairs m a).card
  apply Nat.cast_injective (R := ℚ)
  rw [card_large hm a, card_pairs hm a, weighted_shapesL, weighted_shapesR, map_sum, map_sum]
  refine sum_congr rfl fun lj hlj => ?_
  exact term_eq hm a lj.1 lj.2 (mem_Icc.mp (mem_product.mp hlj).1).1

end card_zeroFixedColumnHook_eq_twoColor_count

-- The summand does not depend on `ν`: the sum over `ν` counts the parts of the second color.
set_option linter.unusedVariables false in
open card_zeroFixedColumnHook_eq_twoColor_count in
/-- **Zero-fixed hooks in column $m$ and two-colored partitions.** Let $n$ and $m \ge 1$ be
natural numbers.
For a partition $\lambda$, write $\lambda_r$ for its $r$-th largest part ($0$ if it has fewer
than $r$ parts), $\lambda'_m$ for the number of its parts that are at least $m$, and
$h_{r,m}(\lambda) = \lambda_r + \lambda'_m - r - m + 1$ for the hook length of the square $(r, m)$.
The partition $\lambda$ has an $h$-fixed hook in column $m$ at row $r$ when $r \ge 1$,
$m \le \lambda_r$ and $h_{r,m}(\lambda) = r + h$.
The number of partitions of $n$ that have a $0$-fixed hook in column $m$ at some row $r \le n$
equals the number of triples $(\mu, \nu, L)$ such that, for some $a \le n$, $\mu$ is a partition
of $a$, $\nu$ is a partition of $n - a$ all of whose parts are at most $m - 1$, and $L$ is a part
of $\mu$ that occurs exactly $L + m - 1$ times in $\mu$ while none of $L + 1, \dots, L + 2m - 2$
is a part of $\mu$.

The pair $(\mu, \nu)$ is a partition of $n$ in which the parts $1, \dots, m - 1$ come in two
colors, $\mu$ collecting the parts of the first color.

Source: Philip Cuthbertson, *Fixed Hooks in Arbitrary Columns of Partitions*, INTEGERS 25
(2025), Article A28, Theorem 1 (`integers-2025-A28-thm-1`). -/
public theorem card_zeroFixedColumnHook_eq_twoColor_count (n m : ℕ) (hm : 1 ≤ m) :
    ((Finset.univ : Finset n.Partition).filter
        (fun p =>
          ((Finset.Icc 1 n).filter (fun s => IsFixedColumnHook p m s 0)).Nonempty)).card =
      ∑ a ∈ Finset.range (n + 1), ∑ μ : a.Partition,
        ∑ ν ∈ (Finset.univ : Finset (n - a).Partition).filter (fun ν => ∀ x ∈ ν.parts, x ≤ m - 1),
          (μ.parts.toFinset.filter (fun L => μ.parts.count L = L + m - 1 ∧
            Disjoint (Finset.Icc (L + 1) (L + 2 * m - 2)) μ.parts.toFinset)).card := by
  classical
  rw [Finset.filter_congr (fun p _ => hook_iff hm p), card_split hm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.sum_const, smul_eq_mul]
  rw [← Finset.mul_sum, ← core hm a, mul_comm]
  rfl

end MetaMathlibExt
