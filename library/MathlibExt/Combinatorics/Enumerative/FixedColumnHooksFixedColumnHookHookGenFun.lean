/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FixedColumnHooks
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.List.Sort
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Fixed column hooks of prescribed size

A partition with a fixed hook of size `k` in column `m` is split into the rows above the
hook, the hook row, the rows below it that still meet column `m`, and the shorter rows.
Finite boxes and bounded multiplicities give the required coefficient of the generating
function.

Source: Philip Cuthbertson, *Fixed Hooks in Arbitrary Columns of Partitions*, INTEGERS 25
(2025), Article A28, Theorem 11 (`integers-2025-A28-thm-11`).
-/

namespace MetaMathlibExt

namespace fixedColumnHook_hook_genFun

open Finset PowerSeries MathlibExt

private def prepend (a : ℕ) : List ℕ ↪ List ℕ where
  toFun := List.cons a
  inj' := fun {_ _} e => (List.cons.inj e).2

@[simp] private theorem prepend_apply (a : ℕ) (l : List ℕ) : prepend a l = a :: l := rfl

/-- Decreasing row lists in a rectangle, including padding by zeros. -/
private def box : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | r + 1, 0 => {List.replicate (r + 1) 0}
  | r + 1, w + 1 => box (r + 1) w ∪ (box r (w + 1)).map (prepend (w + 1))

private theorem mem_box (r w : ℕ) (l : List ℕ) :
    l ∈ box r w ↔ l.length = r ∧ l.Pairwise (· ≥ ·) ∧ ∀ x ∈ l, x ≤ w := by
  induction r generalizing w l with
  | zero => cases l <;> simp [box]
  | succ r ihr =>
    induction w generalizing l with
    | zero =>
      simp only [box, mem_singleton]
      constructor
      · rintro rfl
        simp [List.pairwise_replicate]
      · rintro ⟨hl, _, hm⟩
        exact List.eq_replicate_iff.mpr ⟨hl, fun x hx => Nat.le_zero.mp (hm x hx)⟩
    | succ w ihw =>
      cases l with
      | nil => simp [box, ihw, prepend_apply]
      | cons a l =>
        simp only [box, mem_union, ihw, mem_map, prepend_apply, List.cons.injEq,
          List.length_cons, Nat.succ.injEq, List.pairwise_cons, List.forall_mem_cons]
        constructor
        · rintro (⟨hl, hs, ha, hb⟩ | ⟨t, ht, e, rfl⟩)
          · exact ⟨hl, hs, by omega, fun x hx => (hb x hx).trans (by omega)⟩
          · obtain ⟨hl, hs, hb⟩ := (ihr _ _).mp ht
            exact ⟨hl, ⟨by simpa [← e] using hb, hs⟩, by omega, hb⟩
        · rintro ⟨hl, ⟨ha, hs⟩, haw, hb⟩
          by_cases e : a = w + 1
          · exact Or.inr ⟨l, (ihr _ _).mpr ⟨hl, hs, hb⟩, e.symm, rfl⟩
          · exact Or.inl ⟨hl, ⟨ha, hs⟩, by omega, fun x hx => (ha x hx).trans (by omega)⟩

private theorem sum_box (r w : ℕ) :
    ∑ l ∈ box r w, (X : ℚ⟦X⟧) ^ l.sum = gaussBinom X (r + w) w := by
  induction r generalizing w with
  | zero => simp [box]
  | succ r ihr =>
    induction w with
    | zero => simp [box, List.sum_replicate]
    | succ w ihw =>
      rw [box, sum_union, sum_map, show r + 1 + (w + 1) = (r + 1 + w) + 1 by omega,
        gaussBinom_succ_succ]
      · simp only [prepend_apply, List.sum_cons, pow_add, ← mul_sum, ihr, ihw,
          show r + (w + 1) = r + 1 + w by omega]
      · refine disjoint_left.mpr fun l hl hmap => ?_
        obtain ⟨t, _, rfl⟩ := mem_map.mp hmap
        have := ((mem_box _ _ _).mp hl).2.2 (w + 1) List.mem_cons_self
        omega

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

private def smallParts (j : ℕ) (c : Fin j → ℕ) : Multiset ℕ :=
  ∑ i : Fin j, Multiset.replicate (c i) ((i : ℕ) + 1)

private theorem mem_smallParts (j : ℕ) (c : Fin j → ℕ) (x : ℕ)
    (hx : x ∈ smallParts j c) : 1 ≤ x ∧ x ≤ j := by
  obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp hx
  have hi' := Multiset.eq_of_mem_replicate hi
  subst x
  exact ⟨by omega, by omega⟩

private theorem count_smallParts (j : ℕ) (c : Fin j → ℕ) (i : Fin j) :
    (smallParts j c).count ((i : ℕ) + 1) = c i := by
  have hinj : Function.Injective (fun i : Fin j => (i : ℕ) + 1) := by
    intro i i' he
    exact Fin.ext (Nat.add_right_cancel he)
  simp only [smallParts, Multiset.count_sum', Multiset.count_replicate, hinj.eq_iff]
  simp

private theorem sum_smallParts (j : ℕ) (c : Fin j → ℕ) :
    (smallParts j c).sum = ∑ i : Fin j, ((i : ℕ) + 1) * c i := by
  simp [smallParts, Multiset.sum_sum, Multiset.sum_replicate, mul_comm]

private theorem smallParts_eq (j : ℕ) (c : Multiset ℕ)
    (hc : ∀ x ∈ c, 1 ≤ x ∧ x ≤ j) :
    smallParts j (fun i => c.count ((i : ℕ) + 1)) = c := by
  apply Multiset.ext.mpr
  intro x
  by_cases hi : ∃ i : Fin j, (i : ℕ) + 1 = x
  · obtain ⟨i, rfl⟩ := hi
    exact count_smallParts j _ i
  · have hnc : x ∉ c := by
      intro hx
      obtain ⟨hx1, hxj⟩ := hc x hx
      exact hi ⟨⟨x - 1, by omega⟩, by simp; omega⟩
    have hns : x ∉ smallParts j (fun i => c.count ((i : ℕ) + 1)) := by
      intro hx
      obtain ⟨i, _, hx⟩ := Multiset.mem_sum.mp hx
      exact hi ⟨i, (Multiset.eq_of_mem_replicate hx).symm⟩
    simp [Multiset.count_eq_zero_of_notMem hnc, Multiset.count_eq_zero_of_notMem hns]

private noncomputable def smallGF (n j : ℕ) : ℚ⟦X⟧ :=
  ∏ i : Fin j, ∑ c ∈ range (n + 1), X ^ (((i : ℕ) + 1) * c)

private theorem weighted_smallParts (n j : ℕ) :
    ∑ c ∈ Fintype.piFinset (fun _ : Fin j => range (n + 1)),
      (X : ℚ⟦X⟧) ^ (smallParts j c).sum = smallGF n j := by
  rw [smallGF]
  calc
    _ = ∑ c ∈ Fintype.piFinset (fun _ : Fin j => range (n + 1)),
        ∏ i : Fin j, (X : ℚ⟦X⟧) ^ (((i : ℕ) + 1) * c i) := by
      apply sum_congr rfl
      intro c _
      rw [sum_smallParts, Finset.prod_pow_eq_pow_sum]
    _ = _ := Finset.sum_prod_piFinset (range (n + 1))
      (fun i : Fin j => fun c => (X : ℚ⟦X⟧) ^ (((i : ℕ) + 1) * c))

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
  simpa only [map_sub, sub_eq_zero] using X_pow_dvd_iff.mp hd n (by omega)

private theorem smallGF_approx_inverse (n j : ℕ) :
    (X : ℚ⟦X⟧) ^ (n + 1) ∣ qPochFin X j * smallGF n j - 1 := by
  let I : Ideal ℚ⟦X⟧ := Ideal.span {(X : ℚ⟦X⟧) ^ (n + 1)}
  let F := Ideal.Quotient.mk I
  have hx : F X ^ (n + 1) = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have he : F (qPochFin X j * smallGF n j) = 1 := by
    rw [qPochFin, ← Fin.prod_univ_eq_prod_range, smallGF, ← prod_mul_distrib, map_prod]
    apply prod_eq_one
    intro i _
    simp only [map_mul, map_sub, map_one, map_sum, map_pow, pow_mul]
    have hkill : (F X ^ ((i : ℕ) + 1)) ^ (n + 1) = 0 := by
      rw [← pow_mul]
      apply pow_eq_zero_of_le _ hx
      have hle := Nat.mul_le_mul_right (n + 1) (show 1 ≤ (i : ℕ) + 1 by omega)
      omega
    have hg := geom_sum_mul (F X ^ ((i : ℕ) + 1)) (n + 1)
    rw [hkill] at hg
    linear_combination -hg
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change F (qPochFin X j * smallGF n j - 1) = 0
  simp only [map_sub, map_one, he, sub_self]

private theorem coeff_smallGF_stable (n j : ℕ) (f : ℚ⟦X⟧) :
    coeff n (f * smallGF n j) = coeff n (f * (qPochFin X j)⁻¹) := by
  apply coeff_approx_inverse n (qPochFin X j) (smallGF n j) f
  · simp [qPochFin, map_prod]
  · exact smallGF_approx_inverse n j

private theorem coeff_two_stable (n d j : ℕ) (f : ℚ⟦X⟧) :
    coeff n (f * gaussBinom X (d + n) n * smallGF n j) =
      coeff n (f * (qPochFin X d * qPochFin X j)⁻¹) := by
  calc
    _ = coeff n ((f * gaussBinom X (d + n) n) * (qPochFin X j)⁻¹) :=
      coeff_smallGF_stable n j (f * gaussBinom X (d + n) n)
    _ = coeff n ((f * (qPochFin X j)⁻¹) * gaussBinom X (d + n) n) := by
      congr 1
      ring
    _ = coeff n ((f * (qPochFin X j)⁻¹) * (qPochFin X d)⁻¹) :=
      coeff_box_stable d n (f * (qPochFin X j)⁻¹)
    _ = _ := by
      rw [PowerSeries.mul_inv_rev]
      congr 1
      ring

private abbrev Shape (m : ℕ) := Σ _ : ℕ, List ℕ × List ℕ × (Fin (m - 1) → ℕ)

private def rows (m : ℕ) (t : Shape m) : List ℕ :=
  t.2.1.map (· + (m + t.1 - 1)) ++ (m + t.1 - 1) :: t.2.2.1.map (· + m)

private def parts (m : ℕ) (t : Shape m) : Multiset ℕ :=
  (rows m t : Multiset ℕ) + smallParts (m - 1) t.2.2.2

private theorem coe_append_cons (u v : List ℕ) (a : ℕ) :
    (↑(u ++ a :: v) : Multiset ℕ) = (u : Multiset ℕ) + {a} + (v : Multiset ℕ) := by
  induction u with
  | nil => simp
  | cons b u ih =>
    change {b} + (↑(u ++ a :: v) : Multiset ℕ) =
      {b} + (u : Multiset ℕ) + {a} + (v : Multiset ℕ)
    rw [ih]
    ac_rfl

private def shapes (n m k d : ℕ) : Finset (Shape m) :=
  (Icc 1 k).sigma fun l =>
    box d n ×ˢ (box (k - l) (l - 1) ×ˢ Fintype.piFinset (fun _ : Fin (m - 1) => range (n + 1)))

private theorem mem_shapes {n m k d l : ℕ} {u v : List ℕ} {c : Fin (m - 1) → ℕ} :
    (⟨l, u, v, c⟩ : Shape m) ∈ shapes n m k d ↔
      l ∈ Icc 1 k ∧ u ∈ box d n ∧ v ∈ box (k - l) (l - 1) ∧
        c ∈ Fintype.piFinset (fun _ : Fin (m - 1) => range (n + 1)) := by
  simp [shapes, and_assoc]

private theorem rows_sum (m l : ℕ) (u v : List ℕ) :
    (rows m (⟨l, u, v, fun _ => 0⟩ : Shape m)).sum =
      (u.length + 1) * (m + l - 1) + v.length * m + u.sum + v.sum := by
  simp only [rows, List.sum_append, List.sum_cons, List.sum_map_add, List.sum_replicate,
    List.map_const', nsmul_eq_mul]
  rw [List.map_id', List.map_id']
  rw [Nat.add_mul]
  simp only [one_mul]
  ac_rfl

private theorem parts_sum (m l : ℕ) (u v : List ℕ) (c : Fin (m - 1) → ℕ) :
    (parts m (⟨l, u, v, c⟩ : Shape m)).sum =
      (u.length + 1) * (m + l - 1) + v.length * m + u.sum + v.sum +
        ∑ i : Fin (m - 1), ((i : ℕ) + 1) * c i := by
  rw [parts, Multiset.sum_add, Multiset.sum_coe, sum_smallParts]
  change (rows m (⟨l, u, v, fun _ => 0⟩ : Shape m)).sum + _ = _
  rw [rows_sum]

private theorem rows_ge {n m k d : ℕ} (hm : 1 ≤ m) (t : Shape m) (ht : t ∈ shapes n m k d) :
    ∀ x ∈ rows m t, m ≤ x := by
  obtain ⟨l, u, v, c⟩ := t
  obtain ⟨hl, _, _, _⟩ := mem_shapes.mp ht
  have hl1 := (mem_Icc.mp hl).1
  simp only [rows, List.mem_append, List.mem_cons, List.mem_map]
  rintro x (⟨a, _, rfl⟩ | rfl | ⟨a, _, rfl⟩) <;> omega

private theorem rows_sorted {n m k d : ℕ} (hm : 1 ≤ m) (t : Shape m)
    (ht : t ∈ shapes n m k d) : (rows m t).Pairwise (· ≥ ·) := by
  obtain ⟨l, u, v, c⟩ := t
  obtain ⟨hl, hu, hv, _⟩ := mem_shapes.mp ht
  obtain ⟨hl1, _⟩ := mem_Icc.mp hl
  obtain ⟨_, hsu, _⟩ := (mem_box _ _ _).mp hu
  obtain ⟨_, hsv, hvb⟩ := (mem_box _ _ _).mp hv
  change (u.map (· + (m + l - 1)) ++ (m + l - 1) :: v.map (· + m)).Pairwise (· ≥ ·)
  have hlow : ∀ x ∈ v.map (· + m), x ≤ m + l - 1 := by
    rintro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    have := hvb a ha
    omega
  refine List.pairwise_append.mpr ⟨hsu.map _ (fun _ _ h => by omega),
    List.pairwise_cons.mpr ⟨hlow, hsv.map _ (fun _ _ h => by omega)⟩, ?_⟩
  intro a ha b hb
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
  rcases List.mem_cons.mp hb with rfl | hb
  · omega
  · exact (hlow b hb).trans (by omega)

private theorem parts_pos {n m k d : ℕ} (hm : 1 ≤ m) (t : Shape m)
    (ht : t ∈ shapes n m k d) : ∀ x ∈ parts m t, 1 ≤ x := by
  intro x hx
  rcases Multiset.mem_add.mp hx with hx | hx
  · exact hm.trans (rows_ge hm t ht x hx)
  · exact (mem_smallParts (m - 1) t.2.2.2 x hx).1

private theorem parts_filters {n m k d : ℕ} (hm : 1 ≤ m) (t : Shape m)
    (ht : t ∈ shapes n m k d) :
    (parts m t).filter (m ≤ ·) = (rows m t : Multiset ℕ) ∧
      (parts m t).filter (· < m) = smallParts (m - 1) t.2.2.2 := by
  have hr : (rows m t : Multiset ℕ).filter (m ≤ ·) = rows m t :=
    Multiset.filter_eq_self.mpr (rows_ge hm t ht)
  have hs : (smallParts (m - 1) t.2.2.2).filter (m ≤ ·) = 0 :=
    Multiset.filter_eq_nil.mpr fun x hx hxm => by
      have := (mem_smallParts (m - 1) t.2.2.2 x hx).2
      omega
  have hr' : (rows m t : Multiset ℕ).filter (· < m) = 0 :=
    Multiset.filter_eq_nil.mpr fun x hx hxm => (hxm.not_ge (rows_ge hm t ht x hx))
  have hs' : (smallParts (m - 1) t.2.2.2).filter (· < m) =
      smallParts (m - 1) t.2.2.2 := Multiset.filter_eq_self.mpr fun x hx => by
        have := (mem_smallParts (m - 1) t.2.2.2 x hx).2
        omega
  simp [parts, Multiset.filter_add, hr, hs, hr', hs']

private theorem parts_col {n m k d : ℕ} (hm : 1 ≤ m) (t : Shape m)
    (ht : t ∈ shapes n m k d) :
    ((parts m t).filter (m ≤ ·)).card = d + 1 + (k - t.1) := by
  rw [(parts_filters hm t ht).1]
  obtain ⟨l, u, v, c⟩ := t
  obtain ⟨_, hu, hv, _⟩ := mem_shapes.mp ht
  simp [rows, ((mem_box _ _ _).mp hu).1, ((mem_box _ _ _).mp hv).1]
  omega

private theorem row_at {n a : ℕ} (p : n.Partition) (u v : List ℕ) (c : Multiset ℕ)
    (hp : p.parts = ↑(u ++ a :: v) + c) (hu : ∀ x ∈ u, a ≤ x)
    (hv : ∀ x ∈ v, x ≤ a) (hc : ∀ x ∈ c, x ≤ a) :
    partitionRowLen p (u.length + 1) = a := by
  have han : a ≤ n := Nat.Partition.le_of_mem_parts (p := p) (by simp [hp])
  have cols : ((Icc 1 n).filter (fun j => u.length + 1 ≤ partitionColLen p j)) = Icc 1 a := by
    ext j
    simp only [mem_filter, mem_Icc]
    unfold partitionColLen
    rw [hp, Multiset.filter_add, Multiset.filter_coe, Multiset.card_add, Multiset.coe_card,
      List.filter_append, List.length_append]
    by_cases hj : j ≤ a
    · have e : u.filter (fun b => decide (j ≤ b)) = u :=
        List.filter_eq_self.mpr fun b hb => decide_eq_true (hj.trans (hu b hb))
      simp [e, hj, hj.trans han]
      omega
    · have e : v.filter (fun b => decide (j ≤ b)) = [] :=
        List.filter_eq_nil_iff.mpr fun b hb h => hj ((of_decide_eq_true h).trans (hv b hb))
      have ec : c.filter (j ≤ ·) = 0 := Multiset.filter_eq_nil.mpr
        (fun x hx h => hj (h.trans (hc x hx)))
      simp [hj, e, ec, List.length_filter_le]
  rw [partitionRowLen, cols, Nat.card_Icc]
  omega

private theorem row_in_column {n m a r : ℕ} (p : n.Partition)
    (hm : 1 ≤ m) (hma : m ≤ a) (ha : partitionRowLen p r = a) :
    r ≤ partitionColLen p m := by
  by_contra! hlt
  have hs : ((Icc 1 n).filter (fun j => r ≤ partitionColLen p j)) ⊆ Icc 1 (m - 1) := by
    intro j hj
    obtain ⟨hj, hcol⟩ := mem_filter.mp hj
    refine mem_Icc.mpr ⟨(mem_Icc.mp hj).1, ?_⟩
    by_contra! hmj
    have hmono : partitionColLen p j ≤ partitionColLen p m :=
      Multiset.card_le_card (Multiset.monotone_filter_right _
        (fun _ h => (by omega : m ≤ j).trans h))
    omega
  have hc := card_le_card hs
  rw [Nat.card_Icc] at hc
  change partitionRowLen p r ≤ _ at hc
  omega

private def qualifying (n m k : ℕ) (h : ℤ) : Finset n.Partition :=
  univ.filter fun p => ((Icc 1 n).filter (fun s =>
    IsFixedColumnHook p m s h ∧ partitionHookLength p s m = k)).Nonempty

private theorem qualifies_of_shape {n m k d : ℕ} {h : ℤ} (hm : 1 ≤ m)
    (hd : (d : ℤ) = k - h - 1) (t : Shape m) (ht : t ∈ shapes n m k d)
    (p : n.Partition) (hp : p.parts = parts m t) : p ∈ qualifying n m k h := by
  obtain ⟨l, u, v, c⟩ := t
  obtain ⟨hl, hu, hv, hc⟩ := mem_shapes.mp ht
  obtain ⟨hl1, hlk⟩ := mem_Icc.mp hl
  have hpParts : p.parts = parts m (⟨l, u, v, c⟩ : Shape m) := hp
  change p.parts = (↑(u.map (· + (m + l - 1)) ++ (m + l - 1) :: v.map (· + m)) :
    Multiset ℕ) + smallParts (m - 1) c at hp
  have hrow := row_at p (u.map (· + (m + l - 1))) (v.map (· + m)) (smallParts (m - 1) c)
    hp (by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      omega) (by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have := ((mem_box _ _ _).mp hv).2.2 i hi
      omega) (fun x hx => by have := (mem_smallParts (m - 1) c x hx).2; omega)
  rw [List.length_map, ((mem_box _ _ _).mp hu).1] at hrow
  have hcol : partitionColLen p m = d + 1 + (k - l) := by
    rw [partitionColLen, hpParts]
    exact parts_col hm (⟨l, u, v, c⟩ : Shape m) ht
  have hhook : partitionHookLength p (d + 1) m = k := by
    rw [partitionHookLength, hrow, hcol]
    omega
  have hcard : p.parts.card ≤ n := by
    simpa [p.parts_sum] using
      (Multiset.card_nsmul_le_sum (s := p.parts) (a := 1) (fun _ hx => p.parts_pos hx))
  have hcolle : partitionColLen p m ≤ p.parts.card :=
    Multiset.card_le_card (Multiset.filter_le _ _)
  apply mem_filter.mpr
  refine ⟨mem_univ _, ⟨d + 1, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩⟩⟩
  refine ⟨⟨by omega, hm, ?_, ?_⟩, hhook⟩
  · rw [hrow]
    omega
  · rw [hhook]
    omega

private theorem exists_shape {n m k d : ℕ} {h : ℤ} (hm : 1 ≤ m)
    (hd : (d : ℤ) = k - h - 1) (p : n.Partition) (hp : p ∈ qualifying n m k h) :
    ∃ t ∈ shapes n m k d, p.parts = parts m t := by
  obtain ⟨r, hr⟩ := (mem_filter.mp hp).2
  obtain ⟨hrn, hfixed, hhook⟩ := mem_filter.mp hr
  obtain ⟨hr1, _, hmr, hfix⟩ := hfixed
  have hre : r = d + 1 := by omega
  let q := p.parts.sort (· ≥ ·)
  have hq : (↑q : Multiset ℕ) = p.parts := Multiset.sort_eq ..
  have hlen : r ≤ q.length := by
    by_contra! hlt
    have hcard : p.parts.card < r := by simpa [← hq] using hlt
    have emp : ((Icc 1 n).filter (fun j => r ≤ partitionColLen p j)) = ∅ :=
      filter_eq_empty_iff.mpr fun j _ hj =>
        hcard.not_ge (hj.trans (Multiset.card_le_card (Multiset.filter_le _ _)))
    rw [partitionRowLen, emp, card_empty] at hmr
    omega
  let i := r - 1
  have hi : i < q.length := by dsimp [i]; omega
  let u₀ := q.take i
  let w := q.drop (i + 1)
  let a := q[i]
  have hq' : u₀ ++ a :: w = q := by
    simpa only [u₀, a, w, List.getElem_cons_drop hi] using List.take_append_drop i q
  have hparts : p.parts = ↑(u₀ ++ a :: w) := by rw [hq', hq]
  have hs : (u₀ ++ a :: w).Pairwise (· ≥ ·) := hq' ▸ Multiset.pairwise_sort p.parts (· ≥ ·)
  obtain ⟨hus, hws, huw⟩ := List.pairwise_append.mp hs
  obtain ⟨hwa, hws⟩ := List.pairwise_cons.mp hws
  have hua (x) (hx : x ∈ u₀) : a ≤ x := huw x hx a List.mem_cons_self
  have hui : u₀.length = i := List.length_take.trans (Nat.min_eq_left hi.le)
  have hur : u₀.length + 1 = r := by dsimp [i] at hui; omega
  have ha := row_at p u₀ w 0 (by simpa using hparts) hua hwa (by simp)
  rw [hur] at ha
  have hma : m ≤ a := by rwa [← ha]
  have hcolr : r ≤ partitionColLen p m := row_in_column p hm hma ha
  let l := a - m + 1
  have hal : a = m + l - 1 := by dsimp [l]; omega
  have hl1 : 1 ≤ l := by dsimp [l]; omega
  have hlk : l ≤ k := by
    unfold partitionHookLength at hhook
    dsimp [l]
    omega
  have hcol : partitionColLen p m = r + (k - l) := by
    unfold partitionHookLength at hhook
    dsimp [l]
    omega
  let v₀ := w.filter (fun x => decide (m ≤ x))
  let c₀ := (w : Multiset ℕ).filter (· < m)
  have huFilter : u₀.filter (fun x => decide (m ≤ x)) = u₀ :=
    List.filter_eq_self.mpr fun x hx => decide_eq_true (hma.trans (hua x hx))
  have hcol' : partitionColLen p m = u₀.length + 1 + v₀.length := by
    unfold partitionColLen
    rw [hparts, Multiset.filter_coe, Multiset.coe_card, List.filter_append,
      List.filter_cons, huFilter]
    simp [hma, v₀]
    omega
  have hvl : v₀.length = k - l := by omega
  have hvsort : v₀.Pairwise (· ≥ ·) := by
    dsimp [v₀]
    rw [List.pairwise_filter]
    exact hws.imp fun h _ _ => h
  have hvbounds (x) (hx : x ∈ v₀) : m ≤ x ∧ x ≤ a := by
    have hx' : x ∈ w ∧ decide (m ≤ x) = true := by simpa [v₀] using hx
    exact ⟨of_decide_eq_true hx'.2, hwa x hx'.1⟩
  have hsplit : (v₀ : Multiset ℕ) + c₀ = w := by
    have hv₀ : (v₀ : Multiset ℕ) = (w : Multiset ℕ).filter (m ≤ ·) := by rfl
    rw [hv₀]
    change (w : Multiset ℕ).filter (m ≤ ·) + (w : Multiset ℕ).filter (· < m) = w
    simpa only [Nat.not_le] using Multiset.filter_add_not (m ≤ ·) (w : Multiset ℕ)
  have hc₀ (x) (hx : x ∈ c₀) : 1 ≤ x ∧ x ≤ m - 1 := by
    have hx' := Multiset.mem_filter.mp hx
    have hxw : x ∈ w := by simpa using hx'.1
    have hxp : x ∈ p.parts := by
      rw [hparts]
      simp [hxw]
    exact ⟨p.parts_pos hxp, by omega⟩
  let upper := u₀.map (· - a)
  let lower := v₀.map (· - m)
  let counts : Fin (m - 1) → ℕ := fun j => c₀.count ((j : ℕ) + 1)
  have hu : upper ∈ box d n := by
    refine (mem_box _ _ _).mpr ⟨?_, hus.map _ (fun _ _ e => Nat.sub_le_sub_right e _), ?_⟩
    · simp [upper]
      omega
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have hyn : y ≤ n := Nat.Partition.le_of_mem_parts (p := p) (by simp [hparts, hy])
      omega
  have hv : lower ∈ box (k - l) (l - 1) := by
    refine (mem_box _ _ _).mpr ⟨by simp [lower, hvl],
      hvsort.map _ (fun _ _ e => Nat.sub_le_sub_right e _), ?_⟩
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hym, hya⟩ := hvbounds y hy
    omega
  have hcard : p.parts.card ≤ n := by
    simpa [p.parts_sum] using
      (Multiset.card_nsmul_le_sum (s := p.parts) (a := 1) (fun _ hx => p.parts_pos hx))
  have hc_card : c₀.card ≤ p.parts.card := by
    apply (Multiset.card_le_card (Multiset.filter_le _ _)).trans
    rw [hparts]
    simp
    omega
  have hcounts : counts ∈ Fintype.piFinset (fun _ : Fin (m - 1) => range (n + 1)) := by
    apply Fintype.mem_piFinset.mpr
    intro j
    apply mem_range.mpr
    exact (Multiset.count_le_card _ _).trans (hc_card.trans hcard) |>.trans_lt (by omega)
  refine ⟨⟨l, upper, lower, counts⟩,
    mem_shapes.mpr ⟨mem_Icc.mpr ⟨hl1, hlk⟩, hu, hv, hcounts⟩, ?_⟩
  have unshift (z : List ℕ) (b : ℕ) (hb : ∀ x ∈ z, b ≤ x) :
      (z.map (· - b)).map (· + b) = z := by
    simpa only [List.map_map] using (List.map_congr_left (f := (· + b) ∘ (· - b))
      (g := id) (fun x hx => Nat.sub_add_cancel (hb x hx))).trans (List.map_id _)
  have hsmall : smallParts (m - 1) counts = c₀ := smallParts_eq (m - 1) c₀ hc₀
  change p.parts = (rows m (⟨l, upper, lower, counts⟩ : Shape m) : Multiset ℕ) +
    smallParts (m - 1) counts
  rw [rows, show upper.map (· + (m + l - 1)) = u₀ by
    rw [← hal]; exact unshift u₀ a hua,
    show lower.map (· + m) = v₀ from unshift v₀ m (fun x hx => (hvbounds x hx).1), hsmall]
  rw [hparts]
  calc
    (↑(u₀ ++ a :: w) : Multiset ℕ) = (u₀ : Multiset ℕ) + {a} + (w : Multiset ℕ) :=
      coe_append_cons u₀ w a
    _ = (u₀ : Multiset ℕ) + {m + l - 1} + (v₀ : Multiset ℕ) + c₀ := by
      rw [← hal, ← hsplit]
      ac_rfl
    _ = (↑(u₀ ++ (m + l - 1) :: v₀) : Multiset ℕ) + c₀ := by
      rw [coe_append_cons]

private theorem shapes_inj {n m k d : ℕ} (hm : 1 ≤ m) {t t' : Shape m}
    (ht : t ∈ shapes n m k d) (ht' : t' ∈ shapes n m k d)
    (he : parts m t = parts m t') : t = t' := by
  have erows : (rows m t : Multiset ℕ) = rows m t' := by
    simpa only [(parts_filters hm t ht).1, (parts_filters hm t' ht').1] using
      congrArg (Multiset.filter (m ≤ ·)) he
  have hrows := List.Perm.eq_of_pairwise' (rows_sorted hm t ht) (rows_sorted hm t' ht')
    (Multiset.coe_eq_coe.mp erows)
  obtain ⟨l, u, v, c⟩ := t
  obtain ⟨l', u', v', c'⟩ := t'
  obtain ⟨hl, hu, hv, _⟩ := mem_shapes.mp ht
  obtain ⟨hl', hu', hv', _⟩ := mem_shapes.mp ht'
  have hlk := (mem_Icc.mp hl).2
  have hlk' := (mem_Icc.mp hl').2
  have hlen := congrArg List.length hrows
  simp only [rows, List.length_append, List.length_cons, List.length_map,
    ((mem_box _ _ _).mp hu).1, ((mem_box _ _ _).mp hv).1,
    ((mem_box _ _ _).mp hu').1, ((mem_box _ _ _).mp hv').1] at hlen
  have ell : l = l' := by omega
  subst l'
  have hlu : (u.map (· + (m + l - 1))).length =
      (u'.map (· + (m + l - 1))).length := by simp [((mem_box _ _ _).mp hu).1,
        ((mem_box _ _ _).mp hu').1]
  obtain ⟨eu, ev⟩ := List.append_inj hrows hlu
  have hinj (b : ℕ) : Function.Injective (List.map (· + b) : List ℕ → List ℕ) :=
    List.map_injective_iff.mpr fun _ _ e => Nat.add_right_cancel e
  have eu' : u = u' := hinj (m + l - 1) eu
  have ev' : v = v' := hinj m (List.cons.inj ev).2
  have esmall : smallParts (m - 1) c = smallParts (m - 1) c' := by
    simpa only [(parts_filters hm (⟨l, u, v, c⟩ : Shape m) ht).2,
      (parts_filters hm (⟨l, u', v', c'⟩ : Shape m) ht').2] using
      congrArg (Multiset.filter (· < m)) he
  have ec : c = c' := by
    funext i
    have hi := congrArg (Multiset.count ((i : ℕ) + 1)) esmall
    simpa only [count_smallParts] using hi
  subst u' v' c'
  rfl

private theorem count_shapes (n m k d : ℕ) (h : ℤ) (hm : 1 ≤ m)
    (hd : (d : ℤ) = k - h - 1) :
    ((qualifying n m k h).card : ℚ) =
      coeff n (∑ t ∈ shapes n m k d, (X : ℚ⟦X⟧) ^ (parts m t).sum) := by
  let s := (shapes n m k d).filter fun t => (parts m t).sum = n
  let assemble (t : Shape m) (ht : t ∈ s) : n.Partition :=
    ⟨parts m t, fun hx => by have := parts_pos hm t (mem_filter.mp ht).1 _ hx; omega,
      (mem_filter.mp ht).2⟩
  have e : s.card = (qualifying n m k h).card := by
    apply card_bij assemble
    · intro t ht
      exact qualifies_of_shape hm hd t (mem_filter.mp ht).1 (assemble t ht) (by rfl)
    · intro t ht t' ht' e
      exact shapes_inj hm (mem_filter.mp ht).1 (mem_filter.mp ht').1
        (by simpa [assemble] using congrArg Nat.Partition.parts e)
    · intro p hp
      obtain ⟨t, ht, he⟩ := exists_shape hm hd p hp
      have hn := p.parts_sum
      rw [he] at hn
      exact ⟨t, mem_filter.mpr ⟨ht, hn⟩, Nat.Partition.ext (by simpa [assemble] using he.symm)⟩
  rw [← e, map_sum]
  simpa only [coeff_X_pow, s, eq_comm] using
    (sum_boole (R := ℚ) (fun t : Shape m => (parts m t).sum = n) (shapes n m k d)).symm

private theorem weighted_shapes (n m k d : ℕ) :
    ∑ t ∈ shapes n m k d, (X : ℚ⟦X⟧) ^ (parts m t).sum =
      ∑ l ∈ Icc 1 k,
        X ^ ((d + 1) * (m + l - 1) + (k - l) * m) *
          gaussBinom X (d + n) n * gaussBinom X (k - 1) (l - 1) * smallGF n (m - 1) := by
  unfold shapes
  rw [← sum_sigma' _ _ (fun (l : ℕ) (uvc : List ℕ × List ℕ × (Fin (m - 1) → ℕ)) =>
    (X : ℚ⟦X⟧) ^ (parts m ⟨l, uvc⟩).sum)]
  apply sum_congr rfl
  intro l hl
  obtain ⟨hl1, hlk⟩ := mem_Icc.mp hl
  rw [sum_product]
  simp only [sum_product]
  calc
    _ = (∑ u ∈ box d n, X ^ u.sum) *
        X ^ ((d + 1) * (m + l - 1) + (k - l) * m) *
        (∑ v ∈ box (k - l) (l - 1), X ^ v.sum) *
        (∑ c ∈ Fintype.piFinset (fun _ : Fin (m - 1) => range (n + 1)),
          X ^ (smallParts (m - 1) c).sum) := by
      simp only [sum_mul]
      simp only [mul_sum]
      simp only [sum_mul]
      apply sum_congr rfl
      intro u hu
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro v hv
      apply sum_congr rfl
      intro c hc
      rw [parts_sum, ((mem_box _ _ _).mp hu).1, ((mem_box _ _ _).mp hv).1,
        sum_smallParts]
      simp only [pow_add]
      ring
    _ = _ := by
      rw [sum_box, sum_box, weighted_smallParts,
        show k - l + (l - 1) = k - 1 by omega]
      ring

private theorem exponent_eq (m k d l : ℕ) (h : ℤ) (hm : 1 ≤ m)
    (hd : (d : ℤ) = k - h - 1) (hl : l ∈ Icc 1 k) :
    (((m : ℤ) - 1) * (2 * k - h - l) + k + l * (k - h - 1)).toNat =
      (d + 1) * (m + l - 1) + (k - l) * m := by
  obtain ⟨hl1, hlk⟩ := mem_Icc.mp hl
  have he : ((m : ℤ) - 1) * (2 * k - h - l) + k + l * (k - h - 1) =
      (((d + 1) * (m + l - 1) + (k - l) * m : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ m + l), Nat.cast_sub hlk]
    rw [hd]
    ring
  rw [he, Int.toNat_natCast]

end fixedColumnHook_hook_genFun

@[expose] public section

open PowerSeries MathlibExt fixedColumnHook_hook_genFun

/-- **Generating function for fixed column hooks of size $k$.** Let $n$, $m \ge 1$ and $k \ge 1$
be natural numbers and let $h < k$ be an integer.
For a partition $\lambda$, write $\lambda_r$ for its $r$-th largest part ($0$ if it has fewer
than $r$ parts), $\lambda'_m$ for the number of its parts that are at least $m$, and
$h_{r,m}(\lambda) = \lambda_r + \lambda'_m - r - m + 1$ for the hook length of the square $(r, m)$.
The partition $\lambda$ has an $h$-fixed hook in column $m$ at row $r$ when $r \ge 1$,
$m \le \lambda_r$ and $h_{r,m}(\lambda) = r + h$.
The number of partitions $\lambda$ of $n$ that have an $h$-fixed hook in column $m$ at some row
$r \le n$ with $h_{r,m}(\lambda) = k$ equals the coefficient of $q^n$ in
$$
\sum_{l=1}^{k} \frac{q^{(m-1)(2k-h-l) + k + l(k-h-1)}}{(q;q)_{k-h-1} (q;q)_{m-1}}
\binom{k-1}{l-1}_q,
$$
where $(q;q)_j = \prod_{i=1}^{j} (1 - q^i)$ and $\binom{a}{b}_q$ is the Gaussian binomial
coefficient.

The hypothesis $1 \le k$ follows the source; the proof does not use it.

Source: Philip Cuthbertson, *Fixed Hooks in Arbitrary Columns of Partitions*, INTEGERS 25
(2025), Article A28, Theorem 11 (`integers-2025-A28-thm-11`). -/
public theorem fixedColumnHook_hook_genFun (n m k : ℕ) (h : ℤ) (hm : 1 ≤ m)
    (hk : 1 ≤ k) (hh : h < k) :
    (((Finset.univ : Finset n.Partition).filter (fun p =>
        ((Finset.Icc 1 n).filter (fun s =>
          IsFixedColumnHook p m s h ∧ partitionHookLength p s m = k)).Nonempty)).card : ℚ) =
      coeff n (∑ l ∈ Finset.Icc 1 k,
        X ^ (((m : ℤ) - 1) * (2 * k - h - l) + k + l * (k - h - 1)).toNat *
          (qPochFin (X : ℚ⟦X⟧) ((k : ℤ) - h - 1).toNat * qPochFin X (m - 1))⁻¹ *
          gaussBinom X (k - 1) (l - 1)) := by
  clear hk
  let d := ((k : ℤ) - h - 1).toNat
  have hd : (d : ℤ) = k - h - 1 := Int.toNat_of_nonneg (by omega)
  change ((qualifying n m k h).card : ℚ) = _
  rw [count_shapes n m k d h hm hd, weighted_shapes, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [exponent_eq m k d l h hm hd hl]
  calc
    _ = coeff n ((X ^ ((d + 1) * (m + l - 1) + (k - l) * m) *
          gaussBinom X (k - 1) (l - 1)) * gaussBinom X (d + n) n * smallGF n (m - 1)) := by
      congr 1
      ring
    _ = coeff n ((X ^ ((d + 1) * (m + l - 1) + (k - l) * m) *
          gaussBinom X (k - 1) (l - 1)) *
          (qPochFin X d * qPochFin X (m - 1))⁻¹) :=
      coeff_two_stable n d (m - 1)
        (X ^ ((d + 1) * (m + l - 1) + (k - l) * m) * gaussBinom X (k - 1) (l - 1))
    _ = _ := by
      rw [show ((k : ℤ) - h - 1).toNat = d from rfl]
      congr 1
      ring

end

end MetaMathlibExt
