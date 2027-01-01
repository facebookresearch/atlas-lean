/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCostTernaryCostsDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.Karp.CliqueVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.OfFn
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to sequencing with ternary costs

This module proves
`satDec_polyManyOneRed_sequencingToMinimizeMaximumCumulativeCostTernaryCosts`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCostTernaryCosts

section Helpers

open ComplexityTheory BitstringEncoding
open Cslib.Complexity Karp PolynomialEncoding.StreamScan PolynomialEncoding.FrameLoop
open SequencingToMinimizeMaximumCumulativeCost
  (SequencingToMinimizeMaximumCumulativeCostInstance
    SequencingToMinimizeMaximumCumulativeCostFeasible Task Prec cost bound)
open Finset
open scoped BigOperators

private abbrev Bits := List Bool
private abbrev Instance := SequencingToMinimizeMaximumCumulativeCostInstance
private abbrev Vertex (n : ℕ) := Fin (n + 1)

private def scale (n : ℕ) := (n + 1) * (n + 1)

private def charge (k n : ℕ) := 2 * k * scale n

private def budget (k n : ℕ) := (k + 2) * k * scale n

private abbrev Purchase (k n : ℕ) := Vertex n × Fin (charge k n)
private abbrev Refund (n : ℕ) := (Vertex n × Vertex n) × Fin (scale n)
private abbrev Job (k n : ℕ) := Purchase k n ⊕ Refund n

-- Only one orientation of a missing edge incurs a penalty. The extra vertex always does.
private def full (n : ℕ) (b : Bits) (i j : ℕ) : Bool :=
  decide (i < n) && all2 (fun _ u v => !u.headD false || v.headD false) []
    (bitEncode ((pairs n).map fun p => decide (p = (i, j)))) (bitEncode b)

private def refundPair (n : ℕ) (b : Bits) (i j a : ℕ) : ℕ × ℕ :=
  if a = 0 && !full n b i j then (0, 0) else (0, 1)

private def refundCost {n : ℕ} (b : Bits) (p : Refund n) : ℤ :=
  0 - ((refundPair n b p.1.1 p.1.2 p.2).2 : ℤ)

private def deficit {n : ℕ} (b : Bits) (p : Vertex n × Vertex n) : ℤ :=
  if full n b p.1 p.2 then 0 else 1

private theorem deficit_nonneg {n : ℕ} (b : Bits) (p : Vertex n × Vertex n) :
    0 ≤ deficit b p := by
  unfold deficit
  split <;> omega

private theorem deficit_le {n : ℕ} (b : Bits) (p : Vertex n × Vertex n) :
    deficit b p ≤ 1 := by
  unfold deficit
  split <;> omega

private theorem refundCost_eq {n : ℕ} (b : Bits) (p : Refund n) :
    refundCost b p = -1 + if p.2.val = 0 then deficit b p.1 else 0 := by
  by_cases h : p.2.val = 0 <;> cases hf : full n b p.1.1 p.1.2 <;>
    simp [refundCost, refundPair, deficit, h, hf]

private theorem refundCost_nonpos {n : ℕ} (b : Bits) (p : Refund n) :
    refundCost b p ≤ 0 := by
  rw [refundCost_eq]
  split
  · linarith [deficit_le b p.1]
  · omega

private def penalties {n : ℕ} (b : Bits) (S : Finset (Vertex n)) : ℤ :=
  ∑ p ∈ S ×ˢ S, deficit b p

private theorem penalties_nonneg {n : ℕ} (b : Bits) (S : Finset (Vertex n)) :
    0 ≤ penalties b S :=
  Finset.sum_nonneg fun p _ => deficit_nonneg b p

private theorem penalties_le {n : ℕ} (b : Bits) (S : Finset (Vertex n)) :
    penalties b S ≤ scale n := by
  calc
    penalties b S ≤ ∑ _p ∈ S ×ˢ S, (1 : ℤ) :=
      Finset.sum_le_sum fun p _ => deficit_le b p
    _ ≤ scale n := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, card_product]
      exact_mod_cast Nat.mul_le_mul (by simpa using S.card_le_univ)
        (by simpa using S.card_le_univ)

private theorem penalties_eq_zero {n : ℕ} (b : Bits) (S : Finset (Vertex n)) :
    penalties b S = 0 ↔ ∀ i ∈ S, ∀ j ∈ S, full n b i j = true := by
  rw [penalties, Finset.sum_eq_zero_iff_of_nonneg (fun p _ => deficit_nonneg b p)]
  constructor
  · intro h i hi j hj
    have e := h (i, j) (mem_product.mpr ⟨hi, hj⟩)
    simpa [deficit] using e
  · rintro h ⟨i, j⟩ hij
    obtain ⟨hi, hj⟩ := mem_product.mp hij
    simp [deficit, h i hi j hj]

private theorem refundSum {n : ℕ} (b : Bits) (S : Finset (Vertex n)) :
    ∑ p ∈ (S ×ˢ S) ×ˢ (univ : Finset (Fin (scale n))), refundCost b p =
      -((S.card : ℤ) ^ 2 * scale n) + penalties b S := by
  have hscale : 0 < scale n := by simp [scale]
  let z : Fin (scale n) := ⟨0, hscale⟩
  rw [Finset.sum_product]
  simp only [refundCost_eq, Finset.sum_add_distrib, Finset.sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hz (p : Vertex n × Vertex n) :
      (∑ a : Fin (scale n), if a.val = 0 then deficit b p else 0) = deficit b p := by
    simpa [z, Fin.ext_iff] using (Finset.sum_ite_eq' (s := (univ : Finset (Fin (scale n))))
      (a := z) (b := fun _ => deficit b p))
  simp only [hz, card_product, Nat.cast_mul]
  unfold penalties
  ring

private def purchasesBefore {k n : ℕ} (σ : Job k n → ℕ) (t : ℕ) : Finset (Purchase k n) :=
  univ.filter fun p => σ (.inl p) ≤ t

private def refundsBefore {k n : ℕ} (σ : Job k n → ℕ) (t : ℕ) : Finset (Refund n) :=
  univ.filter fun p => σ (.inr p) ≤ t

private def bill {k n : ℕ} (b : Bits) (σ : Job k n → ℕ) (t : ℕ) : ℤ :=
  (purchasesBefore σ t).card + ∑ p ∈ refundsBefore σ t, refundCost b p

private def respects {k n : ℕ} (σ : Job k n → ℕ) : Prop :=
  ∀ (p : Purchase k n) (q : Refund n),
    p.1 = q.1.1 ∨ p.1 = q.1.2 → σ (.inl p) < σ (.inr q)

-- With all refunds on the earlier vertices collected, the peak is a quadratic in their count.
-- At exactly k earlier vertices, every missing refund raises the cost above the bound.
private theorem fullBill {k n : ℕ} (b : Bits) (S : Finset (Vertex n))
    (x : Vertex n) (hx : x ∉ S) :
    (((insert x S).card * charge k n : ℕ) : ℤ) +
      (∑ p ∈ (S ×ˢ S) ×ˢ (univ : Finset (Fin (scale n))), refundCost b p) =
    (budget k n : ℤ) - ((S.card : ℤ) - k) ^ 2 * scale n + penalties b S := by
  rw [refundSum, card_insert_of_notMem hx]
  push_cast
  unfold charge budget
  push_cast
  ring

private theorem bill_le {k n : ℕ} (b : Bits) (σ : Job k n → ℕ) (t : ℕ)
    (S : Finset (Vertex n)) (x : Vertex n) (hx : x ∉ S)
    (hp : purchasesBefore σ t ⊆ (insert x S) ×ˢ univ)
    (hq : (S ×ˢ S) ×ˢ univ ⊆ refundsBefore σ t)
    (hgood : S.card = k → penalties b S = 0) :
    bill b σ t ≤ budget k n := by
  have hcard : ((purchasesBefore σ t).card : ℤ) ≤
      (((insert x S).card * charge k n : ℕ) : ℤ) := by
    exact_mod_cast (Finset.card_le_card hp).trans_eq (by simp)
  have hrefund := Finset.sum_le_sum_of_subset_of_nonpos hq
    (fun p _ _ => refundCost_nonpos b p)
  have h := (add_le_add hcard hrefund).trans_eq (fullBill b S x hx)
  apply h.trans
  by_cases hk : S.card = k
  · simp [hk, hgood hk]
  · have hne : (S.card : ℤ) - k ≠ 0 := by omega
    have hs : 1 ≤ ((S.card : ℤ) - k) ^ 2 := by
      rcases lt_or_gt_of_ne hne with hl | hl
      · nlinarith [sq_nonneg (((S.card : ℤ) - k) + 1)]
      · nlinarith [sq_nonneg (((S.card : ℤ) - k) - 1)]
    have hm := mul_le_mul_of_nonneg_right hs (show (0 : ℤ) ≤ scale n by positivity)
    linarith [penalties_le b S]

private def earlier {n : ℕ} (r : Vertex n → ℕ) (x : Vertex n) : Finset (Vertex n) :=
  univ.filter fun y => r y < r x

private theorem earlier_card {n k : ℕ} {r : Vertex n → ℕ} (hr : Function.Injective r)
    (hk : k ≤ n) : ∃ x, (earlier r x).card = k := by
  let f := (Finset.univ.image r).orderIsoOfFin
    (by rw [Finset.card_image_of_injective _ hr]; simp :
      (Finset.univ.image r).card = n + 1)
  let g : Vertex n ≃ ↥(Finset.univ.image r) :=
    Equiv.ofBijective (fun x => ⟨r x, mem_image.mpr ⟨x, mem_univ _, rfl⟩⟩)
      ⟨fun _ _ h => hr (congrArg Subtype.val h), by
        intro y
        obtain ⟨x, _, hx⟩ := mem_image.mp y.property
        exact ⟨x, Subtype.ext hx⟩⟩
  let v : Vertex n := ⟨k, by omega⟩
  let x := g.symm (f v)
  refine ⟨x, ?_⟩
  let m := g.trans f.symm.toEquiv
  have hlt (y : Vertex n) : r y < r x ↔ m y < v := by
    change g y < g x ↔ f.symm (g y) < v
    have hx : g x = f v := g.apply_symm_apply _
    rw [hx, ← f.symm_apply_apply v, f.symm.lt_iff_lt]
    simp
  have him : (earlier r x).map m.toEmbedding = univ.filter (fun y : Vertex n => y < v) := by
    ext y
    simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.toEmbedding_apply, earlier]
    exact ⟨fun ⟨a, ha, e⟩ => e ▸ (hlt a).mp ha,
      fun hy => ⟨m.symm y, (hlt _).mpr (by simpa using hy), m.apply_symm_apply y⟩⟩
  rw [← card_map m.toEmbedding, him]
  have hinterval : univ.filter (fun y : Vertex n => y < v) = Finset.Iio v := by
    ext y
    simp
  rw [hinterval, Fin.card_Iio]

-- The last purchase in each vertex block defines its completion time even in an interleaved
-- schedule. At the next completion, only pairs of strictly earlier vertices can have paid out.
private theorem necessary {k n : ℕ} (b : Bits) {σ : Job k n → ℕ}
    (hinj : Function.Injective σ) (hprec : respects σ)
    (hcost : ∀ t, bill b σ (σ t) ≤ budget k n) (hk : k ≤ n) (hk0 : 0 < k) :
    ∃ S : Finset (Vertex n), S.card = k ∧ penalties b S = 0 := by
  classical
  have hc : 0 < charge k n := by simp [charge, scale, hk0]
  let slots (x : Vertex n) : Finset ℕ := univ.image fun a : Fin (charge k n) => σ (.inl (x, a))
  have hs (x : Vertex n) : (slots x).Nonempty := ⟨σ (.inl (x, ⟨0, hc⟩)), by simp [slots]⟩
  let r (x : Vertex n) : ℕ := (slots x).max' (hs x)
  have attained (x : Vertex n) : ∃ a : Fin (charge k n), σ (.inl (x, a)) = r x := by
    obtain ⟨a, _, ha⟩ := mem_image.mp (Finset.max'_mem (slots x) (hs x))
    exact ⟨a, ha⟩
  have before (x : Vertex n) (a : Fin (charge k n)) : σ (.inl (x, a)) ≤ r x :=
    Finset.le_max' (slots x) _
      (mem_image.mpr ⟨a, mem_univ _, rfl⟩)
  have hr : Function.Injective r := by
    intro x y h
    obtain ⟨a, ha⟩ := attained x
    obtain ⟨c, hc⟩ := attained y
    have he := hinj (ha.trans (h.trans hc.symm))
    exact congrArg Prod.fst (Sum.inl.inj he)
  obtain ⟨x, hx⟩ := earlier_card hr hk
  let S := earlier r x
  have hxS : x ∉ S := by simp [S, earlier]
  obtain ⟨a, ha⟩ := attained x
  have hp : (insert x S) ×ˢ univ ⊆ purchasesBefore σ (r x) := by
    rintro ⟨y, c⟩ hy
    simp only [mem_product, mem_insert, mem_univ, and_true, S, earlier, mem_filter,
      true_and] at hy
    simp only [purchasesBefore, mem_filter, mem_univ, true_and]
    exact (before y c).trans ((le_iff_eq_or_lt).mpr (hy.imp_left (congrArg r)))
  have hq : refundsBefore σ (r x) ⊆ (S ×ˢ S) ×ˢ univ := by
    rintro ⟨⟨i, j⟩, c⟩ ht
    have ht' := (mem_filter.mp ht).2
    obtain ⟨u, hu⟩ := attained i
    obtain ⟨v, hv⟩ := attained j
    have hi := hprec (i, u) ((i, j), c) (Or.inl rfl)
    have hj := hprec (j, v) ((i, j), c) (Or.inr rfl)
    rw [hu] at hi
    rw [hv] at hj
    simp [S, earlier, hi.trans_le ht', hj.trans_le ht']
  have hcard : ((((insert x S).card * charge k n : ℕ) : ℤ)) ≤
      (purchasesBefore σ (r x)).card := by
    have hnat : (insert x S).card * charge k n ≤ (purchasesBefore σ (r x)).card := by
      simpa only [card_product, card_univ, Fintype.card_fin] using Finset.card_le_card hp
    exact_mod_cast hnat
  have hrefund := Finset.sum_le_sum_of_subset_of_nonpos hq
    (fun p _ _ => refundCost_nonpos b p)
  have h := (add_le_add hcard hrefund).trans (by simpa [bill, ha] using hcost (.inl (x, a)))
  rw [fullBill b S x hxS, hx] at h
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero] at h
  exact ⟨S, hx, le_antisymm (by linarith) (penalties_nonneg b S)⟩


private def jobIndex {k n : ℕ} :
    Job k n ≃ Fin ((n + 1) * charge k n + (n + 1) * ((n + 1) * scale n)) :=
  (Equiv.sumCongr finProdFinEquiv
    ((Equiv.prodAssoc _ _ _).trans
      ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv))).trans
    finSumFinEquiv

private def buyIndex (k n i a : ℕ) := a + charge k n * i

private def refundIndex (k n i j a : ℕ) :=
  (n + 1) * charge k n + ((a + scale n * j) + ((n + 1) * scale n) * i)

private theorem jobIndex_buy {k n : ℕ} (p : Purchase k n) :
    (jobIndex (.inl p)).val = buyIndex k n p.1 p.2 := rfl

private theorem jobIndex_refund {k n : ℕ} (p : Refund n) :
    (jobIndex (k := k) (.inr p)).val = refundIndex k n p.1.1 p.1.2 p.2 := rfl

private def batch {k n : ℕ} (r : Vertex n → ℕ) : Job k n → ℕ
  | .inl p => r p.1
  | .inr p => max (r p.1.1) (r p.1.2)

private def clock {k n : ℕ} (r : Vertex n → ℕ) (p : Job k n) : ℕ :=
  (jobIndex p).val +
    ((n + 1) * charge k n + (n + 1) * ((n + 1) * scale n)) * batch r p

private theorem clock_lt {k n : ℕ} {r : Vertex n → ℕ} {p q : Job k n}
    (h : batch r p < batch r q) : clock r p < clock r q := by
  have hs := (jobIndex p).isLt
  let width := (n + 1) * charge k n + (n + 1) * ((n + 1) * scale n)
  have hm := Nat.mul_le_mul_left width (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at hm
  change (jobIndex p).val < width at hs
  change (jobIndex p).val + width * batch r p < (jobIndex q).val + width * batch r q
  omega

private theorem clock_inj {k n : ℕ} (r : Vertex n → ℕ) :
    Function.Injective (clock (k := k) r) := by
  intro p q h
  let width := (n + 1) * charge k n + (n + 1) * ((n + 1) * scale n)
  have e := congrArg (· % width) h
  apply jobIndex.injective
  apply Fin.ext
  simpa only [clock, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (jobIndex p).isLt,
    Nat.mod_eq_of_lt (jobIndex q).isLt, width] using e

private theorem clock_respects {k n : ℕ} (r : Vertex n → ℕ) :
    respects (clock (k := k) r) := by
  intro p q h
  have hr : batch r (.inl p) ≤ batch (k := k) r (.inr q) := by
    rcases h with h | h
    · simp [batch, h]
    · simp [batch, h]
  rcases lt_or_eq_of_le hr with hlt | heq
  · exact clock_lt hlt
  · have hi := (finProdFinEquiv p).isLt
    rw [clock, clock, heq, Nat.add_lt_add_iff_right, jobIndex_buy, jobIndex_refund]
    change buyIndex k n p.1 p.2 < (n + 1) * charge k n at hi
    exact hi.trans_le (Nat.le_add_right _ _)

-- Buy the clique vertices first and collect newly unlocked refunds after each vertex.
private theorem sufficient {k n : ℕ} (b : Bits) (A : Finset (Vertex n))
    (ha : A.card = k) (hg : penalties b A = 0) :
    ∃ σ : Job k n → ℕ, Function.Injective σ ∧ respects σ ∧
      ∀ p, bill b σ (σ p) ≤ budget k n := by
  let r (x : Vertex n) := if x ∈ A then x.val else n + 1 + x.val
  have hr : Function.Injective r := by
    intro x y h
    apply Fin.ext
    have hx := x.isLt
    have hy := y.isLt
    unfold r at h
    split at h <;> split at h <;> omega
  refine ⟨clock r, clock_inj r, clock_respects r, fun p => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, batch r p = r x := by
    cases p with
    | inl q => exact ⟨q.1, rfl⟩
    | inr q =>
      rcases le_total (r q.1.1) (r q.1.2) with h | h
      · exact ⟨q.1.2, max_eq_right h⟩
      · exact ⟨q.1.1, max_eq_left h⟩
  let S := earlier r x
  apply bill_le b _ _ S x (by simp [S, earlier])
  · intro q hq
    have ht := (mem_filter.mp hq).2
    have hle : r q.1 ≤ r x := by
      by_contra! h
      exact ht.not_gt (clock_lt (show batch r p < batch r (.inl q) by rw [hx]; exact h))
    simp only [mem_product, mem_univ, and_true, mem_insert, S, earlier, mem_filter, true_and]
    exact (le_iff_eq_or_lt.mp hle).imp_left (fun h => hr h)
  · intro q hq
    obtain ⟨hpair, _⟩ := mem_product.mp hq
    obtain ⟨hi, hj⟩ := mem_product.mp hpair
    have h : batch (k := k) r (.inr q) < batch r p := by
      rw [hx]
      exact max_lt (mem_filter.mp hi).2 (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _, (clock_lt h).le⟩
  · intro hk
    suffices S ⊆ A by
      rw [eq_of_subset_of_card_le this (by omega : A.card ≤ S.card)]
      exact hg
    intro u hu
    by_contra hn
    have hux := (mem_filter.mp hu).2
    have hsub : A ⊆ S := by
      intro v hv
      have hvu : r v < r u := by
        have hv' := v.isLt
        simp only [r, hv, hn, ite_true, ite_false]
        omega
      exact mem_filter.mpr ⟨mem_univ _, hvu.trans hux⟩
    exact hn ((eq_of_subset_of_card_le hsub (by omega : S.card ≤ A.card)).symm ▸ hu)

private def table {α : Type} (n : ℕ) (f : ℕ → List α) := (List.range n).flatMap f

private theorem range_ofFn (m : ℕ) : List.range m = List.ofFn (fun i : Fin m => i.val) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

private theorem ofFn_blocks {α : Type} {m n : ℕ} (f : Fin (m * n) → α) :
    List.ofFn f = table m (fun i => if hi : i < m then
      List.ofFn (fun j : Fin n => f (finProdFinEquiv (⟨i, hi⟩, j))) else []) := by
  rw [List.ofFn_mul]
  unfold table
  rw [range_ofFn m]
  simp only [List.flatMap_def, List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply, dite_eq_left i.isLt]
  congr 1
  funext j
  congr 1
  exact Fin.ext (by simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm])

private def costs (k n : ℕ) (b : Bits) : List (ℕ × ℕ) :=
  List.replicate ((n + 1) * charge k n) (1, 0) ++
    table (n + 1) fun i => table (n + 1) fun j =>
      (List.range (scale n)).map (refundPair n b i j)

private def edges (k n : ℕ) : List (ℕ × ℕ) :=
  table (n + 1) fun i => table (n + 1) fun j =>
    table (scale n) fun a => table (charge k n) fun c =>
      [(buyIndex k n i c, refundIndex k n i j a),
       (buyIndex k n j c, refundIndex k n i j a)]

private def target (k n : ℕ) (b : Bits) : Instance :=
  (costs k n b, edges k n, budget k n, 0)

private def jobPair {k n : ℕ} (b : Bits) : Job k n → ℕ × ℕ
  | .inl _ => (1, 0)
  | .inr p => refundPair n b p.1.1 p.1.2 p.2

private theorem costs_ofFn (k n : ℕ) (b : Bits) :
    costs k n b = List.ofFn (fun i => jobPair b (jobIndex.symm i : Job k n)) := by
  unfold costs
  rw [List.ofFn_add]
  congr 1
  · rw [← List.ofFn_const]
    apply congrArg List.ofFn
    funext i
    have h : Fin.castAdd ((n + 1) * ((n + 1) * scale n)) i =
        jobIndex (.inl (finProdFinEquiv.symm i) : Job k n) := by
      change _ = Fin.castAdd _ (finProdFinEquiv (finProdFinEquiv.symm i))
      rw [Equiv.apply_symm_apply]
    change (1, 0) = jobPair b (jobIndex.symm (Fin.castAdd _ i))
    rw [h, Equiv.symm_apply_apply]
    rfl
  · rw [ofFn_blocks]
    unfold table
    apply List.flatMap_congr
    intro i hi
    have hi' := List.mem_range.mp hi
    rw [dite_eq_left hi', ofFn_blocks]
    apply List.flatMap_congr
    intro j hj
    rw [dite_eq_left (List.mem_range.mp hj), range_ofFn (scale n), List.map_ofFn]
    apply congrArg List.ofFn
    funext a
    change refundPair n b i j a = jobPair b (jobIndex.symm (jobIndex (.inr
      ((⟨i, hi'⟩, ⟨j, List.mem_range.mp hj⟩), a))))
    rw [Equiv.symm_apply_apply]
    rfl

private theorem count (k n : ℕ) (b : Bits) :
    (target k n b).1.length = (n + 1) * charge k n + (n + 1) * ((n + 1) * scale n) := by
  simp [target, costs_ofFn]

private def toTask (k n : ℕ) (b : Bits) : Job k n ≃ Task (target k n b) :=
  jobIndex.trans (finCongr (count k n b).symm)

private theorem mem_edges {k n u v : ℕ} :
    (u, v) ∈ edges k n ↔ ∃ (p : Purchase k n) (q : Refund n),
      (p.1 = q.1.1 ∨ p.1 = q.1.2) ∧
      (jobIndex (.inl p)).val = u ∧ (jobIndex (k := k) (.inr q)).val = v := by
  simp only [edges, table, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, j, hj, a, ha, c, hc, h | h⟩
    · exact ⟨(⟨i, hi⟩, ⟨c, hc⟩), ((⟨i, hi⟩, ⟨j, hj⟩), ⟨a, ha⟩), Or.inl rfl, h.1.symm, h.2.symm⟩
    · exact ⟨(⟨j, hj⟩, ⟨c, hc⟩), ((⟨i, hi⟩, ⟨j, hj⟩), ⟨a, ha⟩), Or.inr rfl, h.1.symm, h.2.symm⟩
  · rintro ⟨⟨i, c⟩, ⟨⟨j, l⟩, a⟩, h | h, he⟩
    · change i = j at h
      subst i
      exact ⟨j, j.isLt, l, l.isLt, a, a.isLt, c, c.isLt, Or.inl ⟨he.1.symm, he.2.symm⟩⟩
    · change i = l at h
      subst i
      exact ⟨j, j.isLt, l, l.isLt, a, a.isLt, c, c.isLt, Or.inr ⟨he.1.symm, he.2.symm⟩⟩

private theorem prec_iff {k n : ℕ} (b : Bits) (s t : Job k n) :
    Prec (target k n b) (toTask k n b s) (toTask k n b t) ↔
      ∃ (p : Purchase k n) (q : Refund n),
        s = .inl p ∧ t = .inr q ∧ (p.1 = q.1.1 ∨ p.1 = q.1.2) := by
  change ((jobIndex s).val, (jobIndex t).val) ∈ edges k n ↔ _
  rw [mem_edges]
  simp only [← Fin.ext_iff, Equiv.apply_eq_iff_eq]
  constructor
  · rintro ⟨p, q, h, hs, ht⟩
    exact ⟨p, q, hs.symm, ht.symm, h⟩
  · rintro ⟨p, q, hs, ht, h⟩
    exact ⟨p, q, h, hs.symm, ht.symm⟩

private theorem cost_job {k n : ℕ} (b : Bits) (p : Job k n) :
    cost (target k n b) (toTask k n b p) = p.elim (fun _ => 1) (refundCost b) := by
  have hi : (jobIndex p).val < (costs k n b).length := (toTask k n b p).isLt
  have h := congrArg (fun l : List (ℕ × ℕ) => l[(jobIndex p).val]?) (costs_ofFn k n b)
  have he : (costs k n b)[(jobIndex p).val] = jobPair b p := by
    simpa [List.getElem?_eq_getElem hi, List.getElem?_ofFn, (jobIndex p).isLt] using h
  change ((costs k n b)[(jobIndex p).val].1 : ℤ) - (costs k n b)[(jobIndex p).val].2 = _
  rw [he]
  cases p with
  | inl p => norm_num [jobPair]
  | inr p => simp [jobPair, refundCost, refundPair]; split <;> rfl

private theorem valid (k n : ℕ) (b : Bits) : WellFormed (target k n b) := by
  let e := toTask k n b
  refine ⟨⟨?_, { irrefl := ?_, trans := ?_ }⟩, ?_⟩
  · rintro ⟨u, v⟩ h
    obtain ⟨p, q, _, rfl, rfl⟩ := mem_edges.mp h
    exact ⟨(e (.inl p)).isLt, (e (.inr q)).isLt⟩
  · intro t
    obtain ⟨s, rfl⟩ := e.surjective t
    rintro ht
    obtain ⟨p, q, hp, hq, _⟩ := (prec_iff b s s).mp ht
    exact Sum.inl_ne_inr (hp.symm.trans hq)
  · intro u v w huv hvw
    obtain ⟨s, rfl⟩ := e.surjective u
    obtain ⟨t, rfl⟩ := e.surjective v
    obtain ⟨z, rfl⟩ := e.surjective w
    obtain ⟨_, q, _, ht, _⟩ := (prec_iff b s t).mp huv
    obtain ⟨p, _, ht', _, _⟩ := (prec_iff b t z).mp hvw
    exact (Sum.inl_ne_inr (ht'.symm.trans ht)).elim
  · intro t
    obtain ⟨p, rfl⟩ := e.surjective t
    rw [cost_job]
    cases p with
    | inl p => exact Or.inr (Or.inr rfl)
    | inr p =>
      change refundCost b p = -1 ∨ refundCost b p = 0 ∨ refundCost b p = 1
      unfold refundCost refundPair
      split <;> norm_num

private theorem prefixCost {k n : ℕ} (b : Bits) (σ : Task (target k n b) → ℕ) (t : ℕ) :
    (∑ p ∈ univ.filter (fun p => σ p ≤ t), cost (target k n b) p) =
      bill b (σ ∘ toTask k n b) t := by
  rw [Finset.sum_filter, ← (toTask k n b).sum_comp, Fintype.sum_sum_type]
  simp only [cost_job, Sum.elim_inl, Sum.elim_inr, bill, purchasesBefore, refundsBefore,
    Function.comp_apply, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

private theorem feasible_iff {k n : ℕ} (b : Bits) :
    SequencingToMinimizeMaximumCumulativeCostFeasible (target k n b) ↔
      ∃ σ : Job k n → ℕ, Function.Injective σ ∧ respects σ ∧
        ∀ p, bill b σ (σ p) ≤ budget k n := by
  let e := toTask k n b
  have hb : bound (target k n b) = (budget k n : ℤ) := by simp [target, bound]
  constructor
  · rintro ⟨σ, hi, hp, hc⟩
    refine ⟨σ ∘ e, hi.comp e.injective, ?_, fun p => ?_⟩
    · intro p q h
      exact hp _ _ ((prec_iff b (.inl p) (.inr q)).mpr ⟨p, q, rfl, rfl, h⟩)
    · rw [← prefixCost, ← hb]
      exact hc (e p)
  · rintro ⟨σ, hi, hp, hc⟩
    refine ⟨σ ∘ e.symm, hi.comp e.symm.injective, ?_, fun p => ?_⟩
    · intro s t h
      obtain ⟨a, rfl⟩ := e.surjective s
      obtain ⟨c, rfl⟩ := e.surjective t
      obtain ⟨i, j, rfl, rfl, hij⟩ := (prec_iff b a c).mp h
      simpa [Function.comp_def] using hp i j hij
    · obtain ⟨x, rfl⟩ := e.surjective p
      rw [prefixCost, hb]
      simpa [Function.comp_def, e] using hc x


private theorem full_iff {n : ℕ} {b : Bits} (hb : b.length = (pairs n).length) (i j : ℕ) :
    full n b i j = true ↔ i < n ∧ (i < j → j < n → adjBits n b i j = true) := by
  let check (p : ℕ × ℕ) (v : Bool) := !(decide (p = (i, j))) || v
  have hzip : all2 (fun _ u v => !u.headD false || v.headD false) []
      (bitEncode ((pairs n).map fun p => decide (p = (i, j)))) (bitEncode b) =
      ((pairs n).zip b).all (fun p => check p.1 p.2) := by
    change all2 _ [] (((_ : List Bool).map bitEncode).map delimit).flatten
      ((b.map bitEncode).map delimit).flatten = _
    rw [all2_frames]
    simp only [List.length_map, hb, decide_true, Bool.true_and,
      List.zip_map_left, List.zip_map_right, List.all_map]
    rfl
  rw [full, hzip, Bool.and_eq_true, decide_eq_true_eq, KGVerify.all_zip_pairs hb check]
  refine and_congr_right fun hi => ⟨?_, ?_⟩
  · intro h hij hj
    simpa [check] using h i j hij hj
  · intro h u v huv hv
    by_cases he : (u, v) = (i, j)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      simpa [check] using h huv hv
    · simp [check, he]

private theorem clique_iff {k n : ℕ} {b : Bits} (hb : b.length = (pairs n).length)
    (hk : k ≤ n) (hk0 : 0 < k) :
    (∃ S, (toGraph n b).IsNClique k S) ↔
      SequencingToMinimizeMaximumCumulativeCostFeasible (target k n b) := by
  rw [feasible_iff]
  constructor
  · rintro ⟨S, hS, hcard⟩
    apply sufficient b (S.map Fin.castSuccEmb) (by simpa using hcard)
    apply (penalties_eq_zero _ _).mpr
    intro i hi j hj
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hi
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hj
    apply (full_iff hb _ _).mpr
    refine ⟨u.isLt, fun h _ => ?_⟩
    exact (hS hu hv (ne_of_lt (show u < v from h))).2
  · rintro ⟨σ, hi, hp, hc⟩
    obtain ⟨S, hs, hg⟩ := necessary b hi hp hc hk hk0
    have hfull := (penalties_eq_zero b S).mp hg
    let f : S ↪ Fin n :=
      ⟨fun i => ⟨i.val.val, ((full_iff hb _ _).mp (hfull _ i.property _ i.property)).1⟩,
        fun _ _ h => Subtype.ext (Fin.ext (congrArg (Fin.val (n := n)) h))⟩
    refine ⟨S.attach.map f, ?_, by simp [hs]⟩
    intro i hi j hj hn
    obtain ⟨u, _, rfl⟩ := mem_map.mp hi
    obtain ⟨v, _, rfl⟩ := mem_map.mp hj
    have edge (a c : S) (h : f a < f c) : adjBits n b (f a) (f c) = true :=
      ((full_iff hb _ _).mp (hfull _ a.property _ c.property)).2 h (f c).isLt
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨hn, edge u v h⟩
    · exact ⟨hn, by rw [adjBits_comm]; exact edge v u h⟩

/-! ### Polynomial-time emission of the cost and precedence tables -/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode polyLengthLe polySize)
open MetaMathlibExt.Complexity.NPComplete.CardinalitySubsetSum (polyFramedLength)

private abbrev Unary (f : Bits → ℕ) := IsPolyTime fun x => List.replicate (f x) false

private theorem unary_const (n : ℕ) : Unary fun _ => n := polyConst _

private theorem unary_length {f : Bits → Bits} (hf : IsPolyTime f) :
    Unary fun x => (f x).length := by
  simpa [Unary, Function.comp_def] using hf.comp (polySize Polynomial.X)

private theorem unary_index : Unary fun x => (firstFrame x).length :=
  unary_length polyFirstFrame

private theorem unary_shift {f : Bits → ℕ} (hf : Unary f) :
    Unary fun x => f (afterFrame x) := polyAfterFrame.comp hf

private theorem unary_add {f g : Bits → ℕ} (hf : Unary f) (hg : Unary g) :
    Unary fun x => f x + g x := by
  simpa only [Unary, List.replicate_add] using polyAppend hf hg

private theorem unary_mul {f g : Bits → ℕ} (hf : Unary f) (hg : Unary g) :
    Unary fun x => f x * g x := by
  have h := polyFlatMapRange (f := fun x _ => List.replicate (g x) false) hf (unary_shift hg)
  simpa [Unary, List.flatMap_def, List.map_const', List.flatten_replicate_replicate] using h

private theorem unary_le {f g : Bits → ℕ} (hf : Unary f) (hg : Unary g) :
    IsPolyTime fun x => decide (f x ≤ g x) := by
  simpa [Function.comp_def] using (polyPair hg hf).comp polyLengthLe

private theorem unary_lt {f g : Bits → ℕ} (hf : Unary f) (hg : Unary g) :
    IsPolyTime fun x => decide (f x < g x) := unary_le (unary_add hf (unary_const 1)) hg

private theorem unary_eq {f g : Bits → ℕ} (hf : Unary f) (hg : Unary g) :
    IsPolyTime fun x => decide (f x = g x) := by
  convert (unary_le hf hg).combine Bool.and (unary_le hg hf) using 2 with x
  simp [le_antisymm_iff]

private theorem polyNat {f : Bits → ℕ} (hf : Unary f) :
    IsPolyTime fun x => bitEncode (f x) := by
  have h (u : Bits) : firstFrame (delimit u) = u := by
    simpa only [List.append_nil] using firstFrame_delimit u []
  simpa only [Function.comp_def, BinaryNatEncoding.bitEncode_nat, h, List.length_replicate] using
    (hf.comp polyFramedLength).comp polyFirstFrame

private theorem polyNatPair {f g : Bits → ℕ} (hf : Unary f) (hg : Unary g) :
    IsPolyTime fun x => bitEncode (f x, g x) :=
  polyPack (polyNat hf) (polyNat hg)

private theorem poly_table {α : Type} [BitstringEncoding α] {n : Bits → ℕ}
    {f : Bits → ℕ → List α} (hn : Unary n)
    (hf : IsPolyTime fun s => bitEncode (f (afterFrame s) (firstFrame s).length)) :
    IsPolyTime fun s => bitEncode (table (n s) (f s)) := by
  convert polyFlatMapRange (f := fun s i => bitEncode (f s i)) hn hf using 2 with s
  change (((table _ _).map bitEncode).map delimit).flatten = _
  simp only [table, List.flatMap_def, List.map_flatten, List.map_map, List.flatten_flatten]
  rfl

-- The reverse column order lets us compare against a column using addition on unary indices.
private theorem flags_eq (n i j : ℕ) :
    (pairs n).map (fun p => decide (p = (i, j))) =
      (List.range n).flatMap fun u => (List.range n).flatMap fun r =>
        if u + r + 1 < n then [decide (u = i) && decide (j + r + 1 = n)] else [] := by
  have hr : (List.range n).reverse = (List.range n).map (fun r => n - 1 - r) := by
    rw [List.range_eq_range', List.reverse_range', Nat.zero_add, ← List.range_eq_range']
  simp only [pairs, List.map_flatMap, hr, List.map_map]
  apply List.flatMap_congr
  intro u hu
  suffices hrow : ∀ l : List ℕ, (∀ r ∈ l, r < n) →
      (((l.map fun r => n - 1 - r).filter (u < ·)).map fun v => decide ((u, v) = (i, j))) =
        l.flatMap (fun r =>
          if u + r + 1 < n then [decide (u = i) && decide (j + r + 1 = n)] else []) by
    exact hrow _ (fun r hr => List.mem_range.mp hr)
  intro l hl
  induction l with
  | nil => rfl
  | cons r rs ih =>
    have h := hl r (by simp)
    have hs := ih (fun a ha => hl a (by simp [ha]))
    simp only [Prod.mk.injEq, Bool.decide_and] at hs
    by_cases hc : u + r + 1 < n
    · have h' : u < n - 1 - r := by omega
      have he : n - 1 - r = j ↔ j + r + 1 = n := by omega
      simp [hc, h', Prod.mk.injEq, he, hs]
    · have h' : ¬u < n - 1 - r := by omega
      simp [hc, h', hs]

private theorem poly_flags {n i j : Bits → ℕ} (hn : Unary n) (hi : Unary i) (hj : Unary j) :
    IsPolyTime fun s => (pairs (n s)).map (fun p => decide (p = (i s, j s))) := by
  simp only [flags_eq]
  apply polyFlatMapRange hn
  apply polyFlatMapRange (unary_shift hn)
  have hu := unary_shift unary_index
  have he := unary_eq hu (unary_shift (unary_shift hi))
  have hcol := unary_add unary_index (unary_const 1)
  have hcol' := unary_eq (unary_add (unary_shift (unary_shift hj)) hcol)
    (unary_shift (unary_shift hn))
  have hvalid := unary_lt (unary_add hu hcol) (unary_shift (unary_shift hn))
  simpa [Function.comp_def, Nat.add_assoc] using
    polyIte hvalid ((he.combine Bool.and hcol').comp isPolyTime_singleton) (polyConst [])

private theorem poly_full {n i j : Bits → ℕ} {b : Bits → Bits}
    (hn : Unary n) (hi : Unary i) (hj : Unary j) (hb : IsPolyTime b) :
    IsPolyTime fun s => full (n s) (b s) (i s) (j s) := by
  apply (unary_lt hi hn).combine Bool.and
  apply polyAll2 (P := fun _ u v => !u.headD false || v.headD false) _ (polyConst [])
    ((poly_flags hn hi hj).comp polyEncode) (hb.comp polyEncode)
  exact (polyNotB (polyHead (polyAfterFrame.comp polyFirstFrame))).combine Bool.or
    (polyHead (polyAfterFrame.comp polyAfterFrame))

private theorem unary_scale {n : Bits → ℕ} (hn : Unary n) : Unary fun s => scale (n s) :=
  unary_mul (unary_add hn (unary_const 1)) (unary_add hn (unary_const 1))

private theorem unary_charge {k n : Bits → ℕ} (hk : Unary k) (hn : Unary n) :
    Unary fun s => charge (k s) (n s) :=
  unary_mul (unary_mul (unary_const 2) hk) (unary_scale hn)

private theorem unary_buyIndex {k n i a : Bits → ℕ} (hk : Unary k) (hn : Unary n)
    (hi : Unary i) (ha : Unary a) : Unary fun s => buyIndex (k s) (n s) (i s) (a s) :=
  unary_add ha (unary_mul (unary_charge hk hn) hi)

private theorem unary_refundIndex {k n i j a : Bits → ℕ} (hk : Unary k) (hn : Unary n)
    (hi : Unary i) (hj : Unary j) (ha : Unary a) :
    Unary fun s => refundIndex (k s) (n s) (i s) (j s) (a s) := by
  have hd := unary_add hn (unary_const 1)
  exact unary_add (unary_mul hd (unary_charge hk hn))
    (unary_add (unary_add ha (unary_mul (unary_scale hn) hj))
      (unary_mul (unary_mul hd (unary_scale hn)) hi))

private theorem poly_costs {k n : Bits → ℕ} {b : Bits → Bits}
    (hk : Unary k) (hn : Unary n) (hb : IsPolyTime b) :
    IsPolyTime fun s => bitEncode (costs (k s) (n s) (b s)) := by
  have hd := unary_add hn (unary_const 1)
  have charges := polyFlatMapRange (f := fun _ _ => delimit (bitEncode ((1, 0) : ℕ × ℕ)))
    (unary_mul hd (unary_charge hk hn)) (polyConst _)
  have hcharges : IsPolyTime fun s =>
      bitEncode (List.replicate ((n s + 1) * charge (k s) (n s)) ((1, 0) : ℕ × ℕ)) := by
    change IsPolyTime fun s =>
      (((List.replicate ((n s + 1) * charge (k s) (n s)) ((1, 0) : ℕ × ℕ)).map
        bitEncode).map delimit).flatten
    simpa [List.flatMap_def, List.map_const'] using charges
  have refunds : IsPolyTime fun s => bitEncode (table (n s + 1) fun i =>
      table (n s + 1) fun j => (List.range (scale (n s))).map (refundPair (n s) (b s) i j)) := by
    apply poly_table hd
    apply poly_table (unary_shift hd)
    simp only [List.map_eq_flatMap]
    apply poly_table (unary_scale (unary_shift (unary_shift hn)))
    have ht := unary_eq unary_index (unary_const 0)
    have hf := poly_full (unary_shift (unary_shift (unary_shift hn)))
      (unary_shift (unary_shift unary_index)) (unary_shift unary_index)
      (polyAfterFrame.comp (polyAfterFrame.comp (polyAfterFrame.comp hb)))
    convert polyIte (ht.combine Bool.and (polyNotB hf))
      (polyConst (bitEncode ([(0, 0)] : List (ℕ × ℕ))))
      (polyConst (bitEncode ([(0, 1)] : List (ℕ × ℕ)))) using 2 with s
    simp only [refundPair, Function.comp_def, apply_ite (fun p : ℕ × ℕ => bitEncode [p])]
  convert polyAppend hcharges refunds using 2 with s
  change ((((costs _ _ _).map bitEncode).map delimit).flatten) = _
  simp only [costs, List.map_append, List.flatten_append]
  rfl

private theorem poly_edges {k n : Bits → ℕ} (hk : Unary k) (hn : Unary n) :
    IsPolyTime fun s => bitEncode (edges (k s) (n s)) := by
  have hd := unary_add hn (unary_const 1)
  unfold edges
  apply poly_table hd
  apply poly_table (unary_shift hd)
  apply poly_table (unary_scale (unary_shift (unary_shift hn)))
  apply poly_table (unary_charge (unary_shift (unary_shift (unary_shift hk)))
    (unary_shift (unary_shift (unary_shift hn))))
  have hk' := unary_shift (unary_shift (unary_shift (unary_shift hk)))
  have hn' := unary_shift (unary_shift (unary_shift (unary_shift hn)))
  have hi := unary_shift (unary_shift (unary_shift unary_index))
  have hj := unary_shift (unary_shift unary_index)
  have hr := unary_refundIndex hk' hn' hi hj (unary_shift unary_index)
  exact polyPack (polyNatPair (unary_buyIndex hk' hn' hi unary_index) hr)
    (polyPack (polyNatPair (unary_buyIndex hk' hn' hj unary_index) hr) (polyConst []))

private theorem poly_target {k n : Bits → ℕ} {b : Bits → Bits}
    (hk : Unary k) (hn : Unary n) (hb : IsPolyTime b) :
    IsPolyTime fun s => bitEncode (target (k s) (n s) (b s)) := by
  have hbudget := unary_mul (unary_mul (unary_add hk (unary_const 2)) hk) (unary_scale hn)
  exact polyPack (poly_costs hk hn hb)
    (polyPack (poly_edges hk hn) (polyNatPair hbudget (unary_const 0)))

private def framePrefix : Bits → Bits :=
  scan (fun q b => if q then if b then (true, [true, true]) else (false, [false])
    else (false, [b])) (fun _ => []) true

private theorem framePrefix_spec (n : ℕ) (s : Bits) :
    framePrefix (List.replicate n true ++ false :: s) = delimit (List.replicate n true) ++ s := by
  have copy (s : Bits) :
      scan (fun q b => if q then if b then (true, [true, true]) else (false, [false])
        else (false, [b])) (fun _ => []) false s = s := by
    induction s with
    | nil => rfl
    | cons b s ih => simpa [scan] using congrArg (b :: ·) ih
  induction n with
  | zero => simp [framePrefix, scan, delimit, copy]
  | succ n ih => simpa [framePrefix, List.replicate_succ, delimit, scan] using ih

private def emptyInstance : Instance := ([], [], 0, 0)

private theorem emptyInstance_yes :
    sequencingToMinimizeMaximumCumulativeCostTernaryCostsDec (bitEncode emptyInstance) = true := by
  classical
  rw [sequencingToMinimizeMaximumCumulativeCostTernaryCostsDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  have noTask (t : Task emptyInstance) : False := Nat.not_lt_zero _ t.isLt
  refine ⟨⟨⟨by simp [emptyInstance],
    { irrefl := fun t => (noTask t).elim, trans := fun t => (noTask t).elim }⟩,
    fun t => (noTask t).elim⟩, ?_⟩
  exact ⟨fun t => (noTask t).elim, fun t => (noTask t).elim, fun t => (noTask t).elim,
    fun t => (noTask t).elim⟩

private def translate (s : Bits) : Bits :=
  let k := (firstFrame (framePrefix s)).length
  let tail := framePrefix (afterFrame (framePrefix s))
  let n := (firstFrame tail).length
  if k = 0 then bitEncode emptyInstance
  else if k ≤ n then bitEncode (target k n (afterFrame tail)) else []

private theorem poly_translate : IsPolyTime translate := by
  have hf : IsPolyTime framePrefix := polyScan _ _ _
  have ht := (hf.comp polyAfterFrame).comp hf
  have hk := unary_length (hf.comp polyFirstFrame)
  have hn := unary_length (ht.comp polyFirstFrame)
  convert polyIte (unary_eq hk (unary_const 0)) (polyConst (bitEncode emptyInstance))
    (polyIte (unary_le hk hn) (poly_target hk hn (ht.comp polyAfterFrame)) (polyConst []))
    using 2 with s
  simp [translate, Function.comp_def]

private theorem translate_correct (k n : ℕ) (b : Bits) (hb : b.length = (pairs n).length) :
    cliqueDec (encodeKG k n b) =
      sequencingToMinimizeMaximumCumulativeCostTernaryCostsDec (translate (encodeKG k n b)) := by
  apply Bool.eq_iff_iff.mpr
  rw [cliqueDec, kgDec_encodeKG_eq_true, and_iff_right hb]
  simp only [translate, encodeKG, framePrefix_spec, firstFrame_delimit, afterFrame_delimit,
    List.length_replicate]
  split
  · rename_i hk
    subst k
    rw [emptyInstance_yes]
    simp
  · rename_i hk
    split
    · rename_i hkn
      rw [clique_iff hb hkn (Nat.pos_of_ne_zero hk)]
      simp [sequencingToMinimizeMaximumCumulativeCostTernaryCostsDec, bitDecode_bitEncode, valid]
    · rename_i hkn
      change _ ↔ false = true
      refine ⟨fun ⟨S, hs⟩ => ?_, by simp⟩
      exact (hkn (by simpa [hs.card_eq] using S.card_le_univ)).elim

end Helpers

open Cslib.Complexity.Karp in
/-- **SAT reduces to SEQUENCING TO MINIMIZE MAXIMUM CUMULATIVE COST with costs in `{-1, 0, 1}`.**
The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS7], comment; Abdel-Wahab
(1976). -/
public theorem satDec_polyManyOneRed_sequencingToMinimizeMaximumCumulativeCostTernaryCosts :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec sequencingToMinimizeMaximumCumulativeCostTernaryCostsDec
    := by
  refine ⟨translate ∘ reduceClique, isPolyTime_reduceClique.comp poly_translate, fun x => ?_⟩
  rw [satDec_eq_cliqueDec_reduceClique, Function.comp_apply, reduceClique]
  cases Cslib.CookLevin.decodeCNF x with
  | none => exact translate_correct 1 0 [] rfl
  | some φ => exact translate_correct φ.length (occs φ).length (cliqueBits φ) (by simp [cliqueBits])

end MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCostTernaryCosts
