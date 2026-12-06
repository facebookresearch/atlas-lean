/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FixedColumnHooks
import Mathlib.Data.List.Sort

/-!
# Fixed first-column hooks of prescribed size

For $k \ge 1$ and an integer $h < k$, two generating functions count partitions with an $h$-fixed
hook in column one: one prescribes the length of its row, the other the length of the hook itself.

## References

* [Philip Cuthbertson, *Fixed Hooks in Arbitrary Columns of Partitions*
  (Theorems 6 and 10)][cuthbertson2025fixedhooks]
-/

namespace MetaMathlibExt
namespace fixedFirstColumnHook_part_genFun

open Finset PowerSeries MathlibExt

@[expose] public def prepend (a : ℕ) : List ℕ ↪ List ℕ where
  toFun := List.cons a
  inj' := fun {_ _} e => (List.cons.inj e).2

public theorem prepend_apply (a : ℕ) (l : List ℕ) : prepend a l = a :: l := rfl

/-- Decreasing row lists in a rectangle, including padding by zeros. -/
@[expose] public def box : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | r + 1, 0 => {List.replicate (r + 1) 0}
  | r + 1, w + 1 => box (r + 1) w ∪
      (box r (w + 1)).map (prepend (w + 1))

public theorem mem_box (r w : ℕ) (l : List ℕ) :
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

public theorem sum_box (r w : ℕ) :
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

/-- Through degree `n`, bounding the width by `n` gives the same coefficients as leaving it
unbounded. This is the specialization of
`coeff_mul_gaussBinom_eq_coeff_mul_inv_qPochFin` to `X`. -/
public theorem coeff_box_stable (r n : ℕ) (f : ℚ⟦X⟧) :
    coeff n (f * gaussBinom X (r + n) n) = coeff n (f * (qPochFin X r)⁻¹) :=
  coeff_mul_gaussBinom_eq_coeff_mul_inv_qPochFin PowerSeries.constantCoeff_X r n f

/-- Read a row of the sorted list using the definition by column lengths. -/
public theorem row_at {n a : ℕ} (p : n.Partition) (u v : List ℕ)
    (hp : p.parts = ↑(u ++ a :: v)) (hu : ∀ x ∈ u, a ≤ x) (hv : ∀ x ∈ v, x ≤ a) :
    partitionRowLen p (u.length + 1) = a := by
  have han : a ≤ n := Nat.Partition.le_of_mem_parts (p := p) (by simp [hp])
  have cols : ((Icc 1 n).filter (fun j => u.length + 1 ≤ partitionColLen p j)) = Icc 1 a := by
    ext j
    simp only [mem_filter, mem_Icc]
    unfold partitionColLen
    rw [hp, Multiset.filter_coe, Multiset.coe_card, List.filter_append, List.length_append]
    by_cases hj : j ≤ a
    · have e : u.filter (fun b => decide (j ≤ b)) = u :=
        List.filter_eq_self.mpr fun b hb => decide_eq_true (hj.trans (hu b hb))
      simp [e, hj, hj.trans han]
    · have e : v.filter (fun b => decide (j ≤ b)) = [] :=
        List.filter_eq_nil_iff.mpr fun b hb h => hj ((of_decide_eq_true h).trans (hv b hb))
      simp [hj, e, List.length_filter_le]
  rw [partitionRowLen, cols, Nat.card_Icc]
  omega

private theorem col_one {n : ℕ} (p : n.Partition) : partitionColLen p 1 = p.parts.card := by
  rw [partitionColLen, Multiset.filter_eq_self.mpr (fun x hx => show 1 ≤ x from p.parts_pos hx)]

private def rows (k : ℕ) (uv : List ℕ × List ℕ) : List ℕ :=
  uv.1.map (· + k) ++ k :: uv.2.map (· + 1)

private theorem rows_pos {k : ℕ} (hk : 1 ≤ k) (uv : List ℕ × List ℕ) :
    ∀ x ∈ rows k uv, 1 ≤ x := by
  simp only [rows, List.mem_append, List.mem_cons, List.mem_map]
  rintro x (⟨a, _, rfl⟩ | rfl | ⟨a, _, rfl⟩) <;> omega

private theorem rows_sorted {r w s k : ℕ} (hk : 1 ≤ k) {u v : List ℕ}
    (hu : u ∈ box r w) (hv : v ∈ box s (k - 1)) :
    (rows k (u, v)).Pairwise (· ≥ ·) := by
  obtain ⟨_, hsu, _⟩ := (mem_box _ _ _).mp hu
  obtain ⟨_, hsv, hkv⟩ := (mem_box _ _ _).mp hv
  have hlow : ∀ x ∈ v.map (· + 1), x ≤ k := by
    rintro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    have := hkv a ha
    omega
  refine List.pairwise_append.mpr ⟨hsu.map _ (fun _ _ h => by omega),
    List.pairwise_cons.mpr ⟨hlow, hsv.map _ (fun _ _ h => by omega)⟩, ?_⟩
  intro a ha b hb
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
  rcases List.mem_cons.mp hb with rfl | hb
  · omega
  · exact (hlow b hb).trans (by omega)

private theorem rows_sum (k : ℕ) (u v : List ℕ) :
    (rows k (u, v)).sum = (u.length + 1) * k + v.length + u.sum + v.sum := by
  simp [rows, List.sum_map_add, List.map_const', List.sum_replicate, add_mul]
  omega

private abbrev Shape := Σ _ : ℕ, List ℕ × List ℕ

/-- With `s` rows below the hook there are `s + d` rows above it, where `d = k - h - 1`. -/
private def shapes (n k d : ℕ) : Finset Shape :=
  (range (n + 1)).sigma (fun s => box (s + d) n ×ˢ box s (k - 1))

private theorem mem_shapes {n k d s : ℕ} {u v : List ℕ} :
    (⟨s, u, v⟩ : Shape) ∈ shapes n k d ↔ s ≤ n ∧ u ∈ box (s + d) n ∧ v ∈ box s (k - 1) := by
  simp [shapes]

private theorem weighted_row_boxes (n k d s : ℕ) :
    ∑ uv ∈ box d n ×ˢ box s (k - 1), (X : ℚ⟦X⟧) ^ (rows k uv).sum =
      X ^ ((d + 1) * k + s) * gaussBinom X (d + n) n * gaussBinom X (s + (k - 1)) (k - 1) := by
  rw [sum_product, ← sum_box, ← sum_box, mul_assoc, sum_mul, mul_sum]
  apply sum_congr rfl
  intro u hu
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro v hv
  rw [rows_sum, ((mem_box _ _ _).mp hu).1, ((mem_box _ _ _).mp hv).1]
  simp only [pow_add, mul_assoc]

private theorem weighted_shapes (n k d : ℕ) :
    ∑ t ∈ shapes n k d, (X : ℚ⟦X⟧) ^ (rows k t.2).sum =
      ∑ s ∈ range (n + 1), X ^ ((s + d + 1) * k + s) *
        gaussBinom X (s + d + n) n * gaussBinom X (s + (k - 1)) (k - 1) := by
  simp only [shapes, sum_sigma, weighted_row_boxes]

private def qualifying (n k : ℕ) (h : ℤ) : Finset n.Partition :=
  univ.filter (fun p => ((Icc 1 n).filter (fun s =>
    IsFixedColumnHook p 1 s h ∧ partitionRowLen p s = k)).Nonempty)

-- Reassembling the two boxes recovers both the part at the cut and the total height.
private theorem row_boxes_spec {n k d s : ℕ} (hk : 1 ≤ k) {u v : List ℕ}
    (hu : u ∈ box d n) (hv : v ∈ box s (k - 1)) (p : n.Partition)
    (hp : p.parts = ↑(rows k (u, v))) :
    partitionRowLen p (d + 1) = k ∧ p.parts.card = d + 1 + s := by
  have hrow := row_at p (u.map (· + k)) (v.map (· + 1)) hp
    (by simp) (by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have := ((mem_box _ _ _).mp hv).2.2 i hi
      omega)
  rw [List.length_map, ((mem_box _ _ _).mp hu).1] at hrow
  refine ⟨hrow, ?_⟩
  simp only [hp, Multiset.coe_card, rows, List.length_append, List.length_map, List.length_cons,
    ((mem_box _ _ _).mp hu).1, ((mem_box _ _ _).mp hv).1]
  omega

private theorem qualifies_of_shape {n k d s : ℕ} {h : ℤ} (hk : 1 ≤ k)
    (hd : (d : ℤ) = k - h - 1) {u v : List ℕ}
    (hu : u ∈ box (s + d) n) (hv : v ∈ box s (k - 1))
    (p : n.Partition) (hp : p.parts = ↑(rows k (u, v))) : p ∈ qualifying n k h := by
  obtain ⟨hrow, hcard⟩ := row_boxes_spec hk hu hv p hp
  have hle : p.parts.card ≤ n := by
    simpa [p.parts_sum] using
      Multiset.card_nsmul_le_sum (s := p.parts) (a := 1) (fun _ hx => p.parts_pos hx)
  refine mem_filter.mpr ⟨mem_univ _, s + d + 1, mem_filter.mpr
    ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ⟨by omega, le_rfl, hrow.ge.trans' hk, ?_⟩, hrow⟩⟩
  rw [partitionHookLength, hrow, col_one, hcard]
  omega

-- Cut the sorted rows at row `r`, before imposing either hook equation.
private theorem exists_row_boxes {n r k : ℕ} (p : n.Partition) (hr : 1 ≤ r)
    (hk : 1 ≤ k) (hrk : partitionRowLen p r = k) :
    ∃ s, p.parts.card = r + s ∧ ∃ u ∈ box (r - 1) n, ∃ v ∈ box s (k - 1),
      p.parts = ↑(rows k (u, v)) := by
  let l := p.parts.sort (· ≥ ·)
  have hl : (↑l : Multiset ℕ) = p.parts := Multiset.sort_eq ..
  have hlen : r ≤ l.length := by
    by_contra! hlt
    have hcard : p.parts.card < r := by simpa [← hl] using hlt
    have emp : ((Icc 1 n).filter (fun j => r ≤ partitionColLen p j)) = ∅ :=
      filter_eq_empty_iff.mpr fun j _ hj =>
        hcard.not_ge (hj.trans (Multiset.card_le_card (Multiset.filter_le _ _)))
    rw [partitionRowLen, emp, card_empty] at hrk
    omega
  let i := r - 1
  have hi : i < l.length := by dsimp [i]; omega
  let u := l.take i
  let v := l.drop (i + 1)
  let a := l[i]
  have hl' : u ++ a :: v = l := by
    simpa only [u, a, v, List.getElem_cons_drop hi] using List.take_append_drop i l
  have hparts : p.parts = ↑(u ++ a :: v) := by rw [hl', hl]
  have hs : (u ++ a :: v).Pairwise (· ≥ ·) := hl' ▸ Multiset.pairwise_sort p.parts (· ≥ ·)
  obtain ⟨hus, hvs, huv⟩ := List.pairwise_append.mp hs
  obtain ⟨hva, hvs⟩ := List.pairwise_cons.mp hvs
  have hua (x) (hx : x ∈ u) : a ≤ x := huv x hx a List.mem_cons_self
  have hui : u.length = i := List.length_take.trans (Nat.min_eq_left hi.le)
  have hur : u.length + 1 = r := by dsimp [i] at hui; omega
  have ha := row_at p u v hparts hua hva
  rw [hur, hrk] at ha
  have hcl : p.parts.card = u.length + (v.length + 1) := by simp [hparts]
  have hpos (x) (hx : x ∈ v) : 1 ≤ x := p.parts_pos (by simp [hparts, hx])
  let upper := u.map (· - k)
  let lower := v.map (· - 1)
  have hu : upper ∈ box (r - 1) n := by
    refine (mem_box _ _ _).mpr ⟨by simpa [upper] using hui,
      hus.map _ (fun _ _ e => Nat.sub_le_sub_right e _), ?_⟩
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have hyn : y ≤ n := Nat.Partition.le_of_mem_parts (p := p) (by simp [hparts, hy])
    omega
  have hv : lower ∈ box v.length (k - 1) := by
    refine (mem_box _ _ _).mpr ⟨List.length_map _,
      hvs.map _ (fun _ _ e => Nat.sub_le_sub_right e _), ?_⟩
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact Nat.sub_le_sub_right ((hva y hy).trans ha.ge) _
  have unshift (l : List ℕ) (b : ℕ) (hb : ∀ x ∈ l, b ≤ x) :
      (l.map (· - b)).map (· + b) = l := by
    simpa only [List.map_map] using (List.map_congr_left (f := (· + b) ∘ (· - b))
      (g := id) (fun x hx => Nat.sub_add_cancel (hb x hx))).trans (List.map_id _)
  refine ⟨v.length, by omega, upper, hu, lower, hv, ?_⟩
  change p.parts = ↑(upper.map (· + k) ++ k :: lower.map (· + 1))
  rw [show upper.map (· + k) = u from unshift u k (fun x hx => ha.le.trans (hua x hx)),
    show lower.map (· + 1) = v from unshift v 1 hpos, ha]
  exact hparts

private theorem exists_shape {n k d : ℕ} {h : ℤ} (hk : 1 ≤ k)
    (hd : (d : ℤ) = k - h - 1) (p : n.Partition) (hp : p ∈ qualifying n k h) :
    ∃ t ∈ shapes n k d, p.parts = ↑(rows k t.2) := by
  obtain ⟨r, hr⟩ := (mem_filter.mp hp).2
  obtain ⟨hrn, ⟨hr, -, -, he⟩, hrk⟩ := mem_filter.mp hr
  obtain ⟨s, hs, u, hu, v, hv, hp⟩ := exists_row_boxes p hr hk hrk
  rw [partitionHookLength, hrk, col_one] at he
  have hrn := (mem_Icc.mp hrn).2
  rw [show r - 1 = s + d by omega] at hu
  exact ⟨⟨s, u, v⟩, mem_shapes.mpr ⟨by omega, hu, hv⟩, hp⟩

private theorem rows_inj {k : ℕ} {u v u' v' : List ℕ} (hlen : u.length = u'.length)
    (he : rows k (u, v) = rows k (u', v')) : u = u' ∧ v = v' := by
  obtain ⟨eu, ev⟩ := List.append_inj he (by simpa only [List.length_map] using hlen)
  have inj (a : ℕ) : Function.Injective (List.map (· + a) : List ℕ → List ℕ) :=
    List.map_injective_iff.mpr fun _ _ e => Nat.add_right_cancel e
  exact ⟨inj k eu, inj 1 (List.cons.inj ev).2⟩

private theorem shapes_inj {n k d : ℕ} (hk : 1 ≤ k) {t t' : Shape}
    (ht : t ∈ shapes n k d) (ht' : t' ∈ shapes n k d)
    (he : (↑(rows k t.2) : Multiset ℕ) = ↑(rows k t'.2)) : t = t' := by
  obtain ⟨s, u, v⟩ := t
  obtain ⟨s', u', v'⟩ := t'
  obtain ⟨_, hu, hv⟩ := mem_shapes.mp ht
  obtain ⟨_, hu', hv'⟩ := mem_shapes.mp ht'
  have hl := List.Perm.eq_of_pairwise' (rows_sorted hk hu hv) (rows_sorted hk hu' hv')
    (Multiset.coe_eq_coe.mp he)
  have hlen := congrArg List.length hl
  simp only [rows, List.length_append, List.length_cons, List.length_map,
    ((mem_box _ _ _).mp hu).1, ((mem_box _ _ _).mp hv).1,
    ((mem_box _ _ _).mp hu').1, ((mem_box _ _ _).mp hv').1] at hlen
  have es : s = s' := by omega
  subst s'
  obtain ⟨rfl, rfl⟩ := rows_inj (((mem_box _ _ _).mp hu).1.trans ((mem_box _ _ _).mp hu').1.symm) hl
  rfl

private theorem count_shapes (n k d : ℕ) (h : ℤ) (hk : 1 ≤ k) (hd : (d : ℤ) = k - h - 1) :
    ((qualifying n k h).card : ℚ) =
      coeff n (∑ t ∈ shapes n k d, (X : ℚ⟦X⟧) ^ (rows k t.2).sum) := by
  let S := (shapes n k d).filter (fun t => n = (rows k t.2).sum)
  let assemble (t : Shape) (ht : t ∈ S) : n.Partition :=
    ⟨↑(rows k t.2), fun hx => rows_pos hk t.2 _ hx,
      (Multiset.sum_coe _).trans (mem_filter.mp ht).2.symm⟩
  have e : S.card = (qualifying n k h).card := by
    apply card_bij assemble
    · rintro ⟨s, u, v⟩ ht
      obtain ⟨_, hu, hv⟩ := mem_shapes.mp (mem_filter.mp ht).1
      exact qualifies_of_shape hk hd hu hv _ rfl
    · intro t ht t' ht' e
      exact shapes_inj hk (mem_filter.mp ht).1 (mem_filter.mp ht').1
        (congrArg Nat.Partition.parts e)
    · intro p hp
      obtain ⟨t, ht, he⟩ := exists_shape hk hd p hp
      have hn := p.parts_sum
      rw [he, Multiset.sum_coe] at hn
      exact ⟨t, mem_filter.mpr ⟨ht, hn.symm⟩, Nat.Partition.ext he.symm⟩
  rw [← e, map_sum]
  simpa only [coeff_X_pow] using (sum_boole (R := ℚ)
    (fun t : Shape => n = (rows k t.2).sum) (shapes n k d)).symm

end fixedFirstColumnHook_part_genFun

open PowerSeries MathlibExt fixedFirstColumnHook_part_genFun

/-- **Partitions with a fixed first-column hook arising from a part of given size.** Let $n$ and $k$
be natural numbers with $k \ge 1$ and let $h < k$ be an integer. The number of partitions
$\lambda$ of $n$ that have an $h$-fixed hook in column $1$ at some row $s$ with $\lambda_s = k$ is
the coefficient of $q^n$ in
$$\sum_{s=0}^{n} \frac{q^{s(k+1)+k(k-h)}}{(q;q)_{s+k-h-1}} \binom{s+k-1}{k-1}_q,$$
where $(q;q)_j = \prod_{i<j} (1 - q^{i+1})$ is the finite $q$-Pochhammer symbol and
$\binom{a}{b}_q$ is the Gaussian binomial coefficient.

The $s$-th term has no monomial below $q^s$, so the count is also the coefficient of $q^n$ in the
full series over all $s \ge 0$. Under $s \mapsto s + k - h$ that series is the paper's
$\sum_{s \ge k-h} q^{(k+1)(s-1)+h+1} \binom{s+h-1}{k-1}_q / (q;q)_{s-1}$, whose lower limit
$k - h$ is a positive row index.

Source: Philip Cuthbertson, *Fixed Hooks in Arbitrary Columns of Partitions*, INTEGERS 25
(2025), Article A28, Theorem 6 (`integers-2025-A28-thm-6`). -/
public theorem fixedFirstColumnHook_part_genFun (n k : ℕ) (h : ℤ) (hk : 1 ≤ k)
    (hh : h < k) :
    (((Finset.univ : Finset n.Partition).filter (fun p =>
        ((Finset.Icc 1 n).filter (fun s =>
          IsFixedColumnHook p 1 s h ∧ partitionRowLen p s = k)).Nonempty)).card : ℚ) =
      coeff n (∑ s ∈ Finset.range (n + 1),
        X ^ ((s : ℤ) * (k + 1) + k * (k - h)).toNat *
          (qPochFin (X : ℚ⟦X⟧) ((s : ℤ) + k - h - 1).toNat)⁻¹ *
          gaussBinom X (s + k - 1) (k - 1)) := by
  let d := ((k : ℤ) - h - 1).toNat
  have hd : (d : ℤ) = k - h - 1 := Int.toNat_of_nonneg (by omega)
  change ((qualifying n k h).card : ℚ) = _
  rw [count_shapes n k d h hk hd, weighted_shapes, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  have hexp : (s : ℤ) * (k + 1) + k * (k - h) = (((s + d + 1) * k + s : ℕ) : ℤ) := by
    push_cast
    rw [hd]
    ring
  have hden : (s : ℤ) + k - h - 1 = ((s + d : ℕ) : ℤ) := by omega
  rw [hexp, hden, Int.toNat_natCast, Int.toNat_natCast, show s + k - 1 = s + (k - 1) by omega]
  rw [mul_right_comm _ (gaussBinom X (s + d + n) n), mul_right_comm _ (qPochFin X (s + d))⁻¹]
  exact coeff_mul_gaussBinom_eq_coeff_mul_inv_qPochFin PowerSeries.constantCoeff_X (s + d) n
    (X ^ ((s + d + 1) * k + s) * gaussBinom X (s + (k - 1)) (k - 1))

namespace fixedFirstColumnHook_hook_genFun

open Finset

-- Fix the length `l` of the hook row, with `d` rows above it and `b` below.
private def slice (n l d b : ℕ) : Finset n.Partition :=
  univ.filter fun p => partitionRowLen p (d + 1) = l ∧ p.parts.card = d + 1 + b

private theorem card_slice (n l d b : ℕ) (hl : 1 ≤ l) :
    ((slice n l d b).card : ℚ) = coeff n (X ^ ((d + 1) * l + b) *
      (qPochFin (X : ℚ⟦X⟧) d)⁻¹ * gaussBinom X (b + (l - 1)) (l - 1)) := by
  let B := box d n ×ˢ box b (l - 1)
  let S := B.filter (fun uv => n = (rows l uv).sum)
  let assemble (uv : List ℕ × List ℕ) (h : uv ∈ S) : n.Partition :=
    ⟨↑(rows l uv), fun hx => rows_pos hl uv _ hx,
      (Multiset.sum_coe _).trans (mem_filter.mp h).2.symm⟩
  have hc : S.card = (slice n l d b).card := by
    apply card_bij assemble
    · rintro ⟨u, v⟩ h
      obtain ⟨hu, hv⟩ := mem_product.mp (mem_filter.mp h).1
      exact mem_filter.mpr ⟨mem_univ _, row_boxes_spec hl hu hv _ rfl⟩
    · rintro ⟨u, v⟩ h ⟨u', v'⟩ h' e
      obtain ⟨hu, hv⟩ := mem_product.mp (mem_filter.mp h).1
      obtain ⟨hu', hv'⟩ := mem_product.mp (mem_filter.mp h').1
      have he := List.Perm.eq_of_pairwise' (rows_sorted hl hu hv) (rows_sorted hl hu' hv')
        (Multiset.coe_eq_coe.mp (congrArg Nat.Partition.parts e))
      have hlen := ((mem_box _ _ _).mp hu).1.trans ((mem_box _ _ _).mp hu').1.symm
      obtain ⟨rfl, rfl⟩ := rows_inj hlen he
      rfl
    · intro p hp
      obtain ⟨hr, hc⟩ := (mem_filter.mp hp).2
      obtain ⟨s, hs, u, hu, v, hv, he⟩ := exists_row_boxes p (by omega) hl hr
      obtain rfl : s = b := by omega
      have hsum : n = (rows l (u, v)).sum := by rw [← Multiset.sum_coe, ← he, p.parts_sum]
      exact ⟨(u, v), mem_filter.mpr ⟨mem_product.mpr ⟨by simpa using hu, hv⟩, hsum⟩,
        Nat.Partition.ext he.symm⟩
  have hw : ((slice n l d b).card : ℚ) = coeff n (∑ uv ∈ B, (X : ℚ⟦X⟧) ^ (rows l uv).sum) := by
    rw [← hc, map_sum]
    simpa only [coeff_X_pow] using (sum_boole (R := ℚ) (fun uv => n = (rows l uv).sum) B).symm
  rw [hw, weighted_row_boxes, mul_right_comm _ (gaussBinom X (d + n) n),
    mul_right_comm _ ((qPochFin X d)⁻¹),
    coeff_mul_gaussBinom_eq_coeff_mul_inv_qPochFin PowerSeries.constantCoeff_X]

-- A hook of length `k` forces the row `d + 1`, and its row length determines the leg.
private theorem hook_row_iff {n k d : ℕ} {h : ℤ} (hd : (d : ℤ) = k - h - 1) (p : n.Partition) :
    ((Icc 1 n).filter (fun s =>
      IsFixedColumnHook p 1 s h ∧ partitionHookLength p s 1 = k)).Nonempty ↔
      partitionRowLen p (d + 1) ∈ Icc 1 k ∧
        p.parts.card = d + 1 + (k - partitionRowLen p (d + 1)) := by
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨_, ⟨_, _, hpos, hfix⟩, hlen⟩ := mem_filter.mp hr
    obtain rfl : r = d + 1 := by omega
    obtain ⟨j, hj⟩ := card_pos.mp hpos
    have hle : d + 1 ≤ p.parts.card :=
      ((mem_filter.mp hj).2 : d + 1 ≤ partitionColLen p j).trans
        (Multiset.card_le_card (Multiset.filter_le _ _))
    rw [partitionHookLength, col_one] at hlen
    exact ⟨mem_Icc.mpr ⟨hpos, by omega⟩, by omega⟩
  · rintro ⟨hl, hc⟩
    obtain ⟨hpos, hlk⟩ := mem_Icc.mp hl
    have hcard : p.parts.card ≤ n := by
      simpa [p.parts_sum] using
        Multiset.card_nsmul_le_sum (s := p.parts) (a := 1) (fun _ hx => p.parts_pos hx)
    have he : partitionHookLength p (d + 1) 1 = k := by
      rw [partitionHookLength, col_one, hc]
      omega
    exact ⟨d + 1, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
      ⟨by omega, le_rfl, hpos, by omega⟩, he⟩⟩

private theorem card_by_row (n k d : ℕ) (h : ℤ) (hd : (d : ℤ) = k - h - 1) :
    ((univ : Finset n.Partition).filter (fun p => ((Icc 1 n).filter (fun s =>
      IsFixedColumnHook p 1 s h ∧ partitionHookLength p s 1 = k)).Nonempty)).card =
      ∑ l ∈ Icc 1 k, (slice n l d (k - l)).card := by
  let row (p : n.Partition) := partitionRowLen p (d + 1)
  let S := univ.filter fun p => row p ∈ Icc 1 k ∧ p.parts.card = d + 1 + (k - row p)
  rw [filter_congr (fun p _ => hook_row_iff hd p)]
  change S.card = _
  rw [card_eq_sum_card_fiberwise (f := row) (t := Icc 1 k) (fun _ hp => (mem_filter.mp hp).2.1)]
  refine sum_congr rfl fun l hl => congrArg Finset.card ?_
  ext p
  simp only [S, slice, mem_filter, mem_univ, true_and, row]
  constructor
  · rintro ⟨⟨_, hc⟩, hr⟩
    exact ⟨hr, hr ▸ hc⟩
  · rintro ⟨hr, hc⟩
    exact ⟨hr ▸ ⟨hl, hc⟩, hr⟩

end fixedFirstColumnHook_hook_genFun

open fixedFirstColumnHook_hook_genFun in
/-- **Partitions with a fixed first-column hook of given size.** Let $n$ and $k$ be natural numbers
with $k \ge 1$ and let $h < k$ be an integer. The number of partitions $\lambda$ of $n$ that have an
$h$-fixed hook in column $1$ at some row $s$ whose hook length is $h_{s,1}(\lambda) = k$ is the
coefficient of $q^n$ in
$$\sum_{l=1}^{k} \frac{q^{k+l(k-h-1)}}{(q;q)_{k-h-1}} \binom{k-1}{l-1}_q,$$
where $(q;q)_j = \prod_{i<j} (1 - q^{i+1})$ is the finite $q$-Pochhammer symbol and
$\binom{a}{b}_q$ is the Gaussian binomial coefficient.

Such a hook sits in row $s = k - h \ge 1$.

Source: Philip Cuthbertson, *Fixed Hooks in Arbitrary Columns of Partitions*, INTEGERS 25
(2025), Article A28, Theorem 10 (`integers-2025-A28-thm-10`). -/
public theorem fixedFirstColumnHook_hook_genFun (n k : ℕ) (h : ℤ) (hk : 1 ≤ k)
    (hh : h < k) :
    (((Finset.univ : Finset n.Partition).filter (fun p =>
        ((Finset.Icc 1 n).filter (fun s =>
          IsFixedColumnHook p 1 s h ∧ partitionHookLength p s 1 = k)).Nonempty)).card : ℚ) =
      coeff n (∑ l ∈ Finset.Icc 1 k, X ^ ((k : ℤ) + l * (k - h - 1)).toNat *
        (qPochFin (X : ℚ⟦X⟧) ((k : ℤ) - h - 1).toNat)⁻¹ * gaussBinom X (k - 1) (l - 1)) := by
  let d := ((k : ℤ) - h - 1).toNat
  have hd : (d : ℤ) = k - h - 1 := Int.toNat_of_nonneg (by omega)
  rw [card_by_row n k d h hd, Nat.cast_sum, map_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  obtain ⟨hl₁, hlk⟩ := Finset.mem_Icc.mp hl
  have hbase : (d + 1) * l + (k - l) = k + l * d := by
    rw [Nat.add_mul, one_mul, Nat.mul_comm d l]
    omega
  have hexp : ((k : ℤ) + l * (k - h - 1)).toNat = k + l * d := by
    rw [← hd, ← Nat.cast_mul, ← Nat.cast_add, Int.toNat_natCast]
  have htop : k - l + (l - 1) = k - 1 := by
    apply Nat.succ.inj
    change k - l + (l - 1) + 1 = k - 1 + 1
    rw [Nat.add_assoc, Nat.sub_add_cancel hl₁, Nat.sub_add_cancel hlk, Nat.sub_add_cancel hk]
  rw [card_slice n l d (k - l) hl₁, hexp, hbase, htop]

end MetaMathlibExt
