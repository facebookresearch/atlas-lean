/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.O3UnitChainsNoWaitTotalTardinessDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.ColorToFourBin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.PartitionSizes
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# SAT reduces to total tardiness in a no-wait open shop with three machines

We use the exact four-item bins of the reduction for weighted completion on two parallel
machines. A job occupies three consecutive steps, so we can sample every third step and
round down to a schedule of ticks of capacity three. In each bin two lanes have prescribed
completion times. A separator fills all three lanes. An item of size `a` becomes a chain
of length `2h`, with `h = a + B + 1`. Pairing its two halves gives a lower bound on twice
the cost. Equality forces the chain to be consecutive and every filler to be punctual.

The reduction is derived here. The references for the classification are those of the
original statement:

* P. Brucker and S. Knust, *Complexity results for scheduling problems*,
  http://www2.informatik.uni-osnabrueck.de/knust/class/, class `o_now`, entry
  `O3|p_ij=1;chains;no-wait|ΣT_i` (not read; unverified).
* V. G. Timkovsky, *Identical parallel machines vs. unit-time shops and preemptions vs. chains
  in scheduling complexity*, European Journal of Operational Research 149 (2003), 355-376,
  doi:10.1016/S0377-2217(02)00767-1 (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.O3UnitChainsNoWaitTotalTardiness

open Finset
open F3UnitChainsLateJobs (F3UnitChainsLateJobsInstance ChainsWellFormed WellFormed)
open O3UnitChainsNoWaitLateJobs (IsNoWaitSchedule)
open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding

private def finish (r : ℕ) := 3 * (r + 1)

private def Ticks {n : ℕ} (A : List (ℕ × ℕ)) (r : Fin n → ℕ) (l : Fin n → Fin 3) :=
  Function.Injective (fun j => (r j, l j)) ∧
    ∀ i j, (i.val, j.val) ∈ A → r i < r j

-- Every step of the three-step interval is occupied, regardless of machine order.
private theorem occupied {n : ℕ} {A : List (ℕ × ℕ)} {S : Fin n → ℕ} {σ : Fin 3 → Fin n → ℕ}
    (hs : IsNoWaitSchedule 3 n A S σ) (j : Fin n) (t : ℕ) (ha : S j ≤ t) (hb : t < S j + 3) :
    ∃ k, σ k j = t := by
  have inj := hs.1.2.1 j
  have h₀ := hs.2 0 j
  have h₁ := hs.2 1 j
  have h₂ := hs.2 2 j
  have h₀₁ : σ 0 j ≠ σ 1 j := inj.ne (by decide)
  have h₀₂ : σ 0 j ≠ σ 2 j := inj.ne (by decide)
  have h₁₂ : σ 1 j ≠ σ 2 j := inj.ne (by decide)
  by_contra! h
  have := h 0
  have := h 1
  have := h 2
  omega

private theorem feasible_iff_ticks (I : F3UnitChainsLateJobsInstance) :
    O3UnitChainsNoWaitTotalTardinessFeasible I ↔
    ∃ (r : Fin I.1.length → ℕ) (l : Fin I.1.length → Fin 3), Ticks I.2.1 r l ∧
      ∑ j, (finish (r j) - I.1.get j) ≤ I.2.2 := by
  constructor
  · rintro ⟨S, σ, hs, hcost⟩
    let r := fun j => S j / 3
    choose l hl using fun j => occupied hs j (3 * r j + 2) (by unfold r; omega) (by unfold r; omega)
    refine ⟨r, l, ⟨?_, ?_⟩, le_trans (sum_le_sum ?_) hcost⟩
    · intro i j h
      obtain ⟨hr, he⟩ := Prod.mk.inj h
      apply hs.1.1 (l i)
      rw [hl, he, hl, hr]
    · intro i j h
      obtain ⟨a, ha⟩ := occupied hs i (S i + 2) (by omega) (by omega)
      obtain ⟨b, hb⟩ := occupied hs j (S j) le_rfl (by omega)
      have := hs.1.2.2 i j h a b
      unfold r
      omega
    · intro i _
      unfold finish r
      omega
  · rintro ⟨r, l, ⟨hinj, hprec⟩, hcost⟩
    let σ := fun (k : Fin 3) j => 3 * r j + (k + l j).val
    refine ⟨fun j => 3 * r j, σ, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · intro k i j h
      unfold σ at h
      have hr : r i = r j := by omega
      have he : k + l i = k + l j := Fin.ext (by omega)
      exact hinj (Prod.ext hr (add_left_cancel he))
    · intro j k k' h
      have he : k + l j = k' + l j := Fin.ext (Nat.add_left_cancel h)
      exact add_right_cancel he
    · intro i j h k k'
      have := hprec i j h
      unfold σ
      omega
    · intro k j
      dsimp only [σ]
      omega
    · simpa only [finish, Nat.mul_succ] using hcost

-- For `3T` jobs compare the occupied slots to the rectangle of the first `T` ticks.
-- The deficit from a common ceiling vanishes off the rectangle.
private theorem slot_sum {J : Type} [Fintype J] (T : ℕ) (r : J → ℕ) (l : J → Fin 3)
    (hn : Fintype.card J = 3 * T) (hi : Function.Injective (fun j => (r j, l j))) :
    3 * (∑ t ∈ range T, finish t) ≤ ∑ j, finish (r j) ∧
    (3 * (∑ t ∈ range T, finish t) = ∑ j, finish (r j) ↔ ∀ j, r j < T) := by
  classical
  let slots := (range T) ×ˢ (univ : Finset (Fin 3))
  let f := fun j => (r j, l j)
  have hc : slots.card = Fintype.card J := by simp [slots, hn, Nat.mul_comm]
  have hs : (∑ x ∈ slots, finish x.1) = 3 * ∑ t ∈ range T, finish t := by
    simp [slots, sum_product, mul_sum]
  have eq (h : ∀ j, r j < T) : 3 * (∑ t ∈ range T, finish t) = ∑ j, finish (r j) := by
    have sub : univ.image f ⊆ slots := by
      simpa [image_subset_iff, slots, f] using h
    have he := eq_of_subset_of_card_le sub (by rw [card_image_of_injective _ hi, card_univ, hc])
    rw [← hs, ← he, sum_image hi.injOn]
  by_cases hall : ∀ j, r j < T
  · exact ⟨(eq hall).le, iff_of_true (eq hall) hall⟩
  push Not at hall
  obtain ⟨j, hj⟩ := hall
  let d := fun x : ℕ × Fin 3 => 3 * T - finish x.1
  have hd : (∑ i, d (f i)) ≤ ∑ x ∈ slots, d x := by
    rw [← sum_image hi.injOn (f := d)]
    apply le_trans (b := ∑ x ∈ univ.image f ∪ slots, d x) (sum_le_sum_of_subset subset_union_left)
    apply le_of_eq
    symm
    refine sum_subset subset_union_right ?_
    intro x _ hx
    simp [slots] at hx
    simp only [d, finish]
    omega
  have he : (∑ x ∈ slots, d x) + 3 * (∑ t ∈ range T, finish t) = Fintype.card J * (3 * T) := by
    rw [← hs, ← sum_add_distrib]
    calc
      _ = ∑ _x ∈ slots, 3 * T := sum_congr rfl fun x hx => by
        have := mem_range.mp (mem_product.mp hx).1
        simp only [d, finish]
        omega
      _ = _ := by simp [hc]
  have hlt : Fintype.card J * (3 * T) < (∑ i, d (f i)) + ∑ i, finish (r i) := by
    rw [← sum_add_distrib, ← card_univ, ← smul_eq_mul, ← sum_const]
    exact sum_lt_sum (fun i _ => by simp only [d, f, finish]; omega)
      ⟨j, mem_univ _, by simp only [d, f, finish]; omega⟩
  exact ⟨by omega, ⟨fun h => by omega, eq⟩⟩

-- A row gives the date and whether to draw an arc to the next row.
private abbrev Row := ℕ × Bool

private def links (rows : List Row) : List (ℕ × ℕ) :=
  ((rows.zipIdx.filter fun x => x.1.2).map fun x => (x.2, x.2 + 1))

private theorem mem_links {rows : List Row} {x y : ℕ} :
    (x, y) ∈ links rows ↔ ∃ h : x < rows.length, rows[x].2 = true ∧ y = x + 1 := by
  simp only [links, List.mem_map, List.mem_filter, List.mem_zipIdx_iff_getElem?,
    Prod.mk.injEq, List.getElem?_eq_some_iff]
  constructor
  · rintro ⟨⟨r, i⟩, ⟨⟨h, hr⟩, hb⟩, rfl, rfl⟩
    exact ⟨h, hr ▸ hb, rfl⟩
  · rintro ⟨h, hb, rfl⟩
    exact ⟨(rows[x], x), ⟨⟨h, rfl⟩, hb⟩, rfl, rfl⟩

private theorem links_wf (rows : List Row)
    (hb : ∀ i : Fin rows.length, (rows.get i).2 = true → i.val + 1 < rows.length) :
    ChainsWellFormed rows.length (links rows) := by
  have step : ∀ a ∈ links rows, a.2 = a.1 + 1 := by
    rintro ⟨x, y⟩ h
    exact (mem_links.mp h).choose_spec.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have nd : (rows.zipIdx.map Prod.snd).Nodup := by
      rw [List.zipIdx_map_snd]
      exact List.nodup_range'
    apply List.Nodup.of_map (f := Prod.fst)
    rw [links, List.map_map]
    exact nd.sublist (List.filter_sublist.map Prod.snd)
  · rintro ⟨x, y⟩ h
    obtain ⟨hx, hh, rfl⟩ := mem_links.mp h
    exact ⟨hx, hb ⟨x, hx⟩ hh⟩
  · intro a ha b hb' h
    exact Prod.ext h (by rw [step a ha, step b hb', h])
  · intro a ha b hb' h
    rw [step a ha, step b hb'] at h
    exact Prod.ext (Nat.add_right_cancel h) ((step a ha).trans (h.trans (step b hb').symm))
  · intro i h
    suffices ∀ x y, Relation.TransGen (fun a b => (a, b) ∈ links rows) x y → x < y from
      lt_irrefl i (this i i h)
    intro x y hxy
    induction hxy with
    | single h => exact (mem_links.mp h).elim fun _ hh => by omega
    | tail _ h ih => exact (mem_links.mp h).elim fun _ hh => by omega

private def half (B a : ℕ) := a + B + 1
private def span (B : ℕ) := 2 * (5 * B + 4) + 1
private def barrier (B b : ℕ) := b * span B + (span B - 1)
private def line (D h j : ℕ) : Row := (if j < h then D else 0, decide (j + 1 < 2 * h))
private def block (B D a : ℕ) : List Row :=
  (List.range (2 * half B a)).map (line D (half B a))

private abbrev Piece (B : ℕ) (as : List ℕ) :=
  Σ i : Fin as.length, Fin (2 * half B (as.get i))

private def pieceRow {B : ℕ} {as : List ℕ} (D : ℕ) (x : Piece B as) :=
  line D (half B (as.get x.1)) x.2.val

private def follows {B : ℕ} {as : List ℕ} (x y : Piece B as) : Prop :=
  x.1 = y.1 ∧ y.2.val = x.2.val + 1

private theorem sum_get_map {α : Type} (xs : List α) (f : α → ℕ) :
    (xs.map f).sum = ∑ i, f (xs.get i) := by
  conv_lhs => rw [← List.ofFn_get xs, List.map_ofFn, List.sum_ofFn]
  rfl

-- Number the item jobs by consecutive blocks. The remaining rows have no outgoing arcs.
private theorem layout (B D : ℕ) (as : List ℕ) :
    ∃ e : Piece B as ≃ Fin (as.flatMap (block B D)).length,
      (∀ x, (as.flatMap (block B D)).get (e x) = pieceRow D x) ∧
      ∀ x y, follows x y → (e y).val = (e x).val + 1 := by
  let g := block B D
  let off := fun i : Fin as.length => ((as.take i.val).flatMap g).length
  have size (i : Fin as.length) : (g (as.get i)).length = 2 * half B (as.get i) := by
    simp [g, block]
  have step (i : Fin as.length) : off i + 2 * half B (as.get i) =
      ((as.take (i.val + 1)).flatMap g).length := by
    rw [List.take_succ_eq_append_getElem i.isLt, List.flatMap_append, List.length_append,
      List.flatMap_singleton, ← size]
    rfl
  have mono (i j : ℕ) (h : i ≤ j) : ((as.take i).flatMap g).length ≤
      ((as.take j).flatMap g).length := by
    exact ((List.take_sublist_take_left h).flatMap g).length_le
  let pos : Piece B as → Fin (as.flatMap g).length := fun x =>
    ⟨off x.1 + x.2.val, by
      have h := mono (x.1.val + 1) as.length x.1.isLt
      rw [List.take_length, ← step] at h
      exact lt_of_lt_of_le (Nat.add_lt_add_left x.2.isLt _) h⟩
  have sep (x y : Piece B as) (h : x.1 < y.1) : (pos x).val < (pos y).val := by
    have he := mono (x.1.val + 1) y.1.val h
    rw [← step] at he
    change _ ≤ off y.1 at he
    exact (Nat.add_lt_add_left x.2.isLt _).trans_le (he.trans (Nat.le_add_right ..))
  have inj : Function.Injective pos := by
    intro x y h
    have he : x.1 = y.1 := le_antisymm
      (le_of_not_gt fun hl => (sep y x hl).ne (congrArg Fin.val h.symm))
      (le_of_not_gt fun hl => (sep x y hl).ne (congrArg Fin.val h))
    rcases x with ⟨x, i⟩
    rcases y with ⟨y, j⟩
    change x = y at he
    subst y
    have := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h) : i.val = j.val)
    subst j
    rfl
  have bij : Function.Bijective pos := by
    refine (Fintype.bijective_iff_injective_and_card pos).2 ⟨inj, ?_⟩
    simp only [Piece, Fintype.card_sigma, Fintype.card_fin, List.length_flatMap, sum_get_map, size]
  refine ⟨Equiv.ofBijective pos bij, ?_, ?_⟩
  · intro x
    change (as.flatMap g)[off x.1 + x.2.val]'(pos x).isLt = _
    have split : as.flatMap g = (as.take x.1.val).flatMap g ++
        (g (as.get x.1) ++ (as.drop (x.1.val + 1)).flatMap g) := by
      rw [← List.flatMap_cons, ← List.flatMap_append, List.get_eq_getElem,
        ← List.drop_eq_getElem_cons x.1.isLt, List.take_append_drop]
    have hx : x.2.val < (g (as.get x.1)).length := (size _).symm ▸ x.2.isLt
    rw [List.getElem_of_eq split, List.getElem_append_right (Nat.le_add_right ..)]
    simp only [Nat.add_sub_cancel_left, List.getElem_append_left hx]
    simp [g, block, pieceRow]
  · rintro x y ⟨h, h'⟩
    change off y.1 + y.2.val = off x.1 + x.2.val + 1
    rw [h', ← h, Nat.add_assoc]

private abbrev Filler (p B : ℕ) := Fin (p * span B) ⊕ Fin (p * span B) ⊕ Fin p
private abbrev Job (p B : ℕ) (as : List ℕ) := Piece B as ⊕ Filler p B

private def fixed {p B : ℕ} : Filler p B → ℕ
  | .inl i => i.val
  | .inr (.inl i) => i.val
  | .inr (.inr b) => barrier B b.val

private def fillRow (r : ℕ) : Row := (finish r, false)

private def rows (p B : ℕ) (as : List ℕ) : List Row :=
  let T := p * span B
  as.flatMap (block B (3 * T)) ++
    ((List.range T).map fillRow ++
      ((List.range T).map fillRow ++ (List.range p).map (fillRow ∘ barrier B)))

private def entry {p B : ℕ} {as : List ℕ} : Job p B as → Row
  | .inl x => pieceRow (3 * (p * span B)) x
  | .inr f => fillRow (fixed f)

private def budget (p B : ℕ) (as : List ℕ) : ℕ :=
  -- One lane of completions, less the barriers, plus the minimum pair gaps.
  let T := p * span B
  let ds := ((List.range p).map (finish ∘ barrier B)).sum
  let loss := (as.map fun a => 3 * half B a * half B a).sum
  (((List.range T).map finish).sum + loss - ds) / 2

private def calendar (p B : ℕ) (as : List ℕ) : F3UnitChainsLateJobsInstance :=
  ((rows p B as).map Prod.fst, links (rows p B as), budget p B as)

private def joinRows {α β : Type} (a b : List Row) (ea : α ≃ Fin a.length)
    (eb : β ≃ Fin b.length) : α ⊕ β ≃ Fin (a ++ b).length :=
  ((Equiv.sumCongr ea eb).trans finSumFinEquiv).trans (finCongr List.length_append.symm)

private theorem joinRows_get {α β : Type} (a b : List Row) (ea : α ≃ Fin a.length)
    (eb : β ≃ Fin b.length) (x : α ⊕ β) :
    (a ++ b).get (joinRows a b ea eb x) = Sum.elim (a.get ∘ ea) (b.get ∘ eb) x := by
  cases x with
  | inl i => exact List.getElem_append_left (ea i).isLt
  | inr j =>
    change (a ++ b)[a.length + (eb j).val]'(by simp) = b[(eb j).val]
    rw [List.getElem_append_right (Nat.le_add_right ..)]
    simp

private def rangeRows (n : ℕ) (f : ℕ → Row) : Fin n ≃ Fin ((List.range n).map f).length :=
  finCongr (by simp)

private theorem rangeRows_get (n : ℕ) (f : ℕ → Row) (i : Fin n) :
    ((List.range n).map f).get (rangeRows n f i) = f i.val := by
  simp [rangeRows]

private theorem positions (p B : ℕ) (as : List ℕ) :
    ∃ e : Job p B as ≃ Fin (rows p B as).length,
      (∀ x, (rows p B as).get (e x) = entry x) ∧
      ∀ x y : Piece B as, follows x y → (e (.inl y)).val = (e (.inl x)).val + 1 := by
  obtain ⟨e, h, hs⟩ := layout B (3 * (p * span B)) as
  let a := rangeRows (p * span B) fillRow
  let b := rangeRows p (fillRow ∘ barrier B)
  refine ⟨joinRows _ _ e (joinRows _ _ a (joinRows _ _ a b)), ?_, hs⟩
  intro j
  unfold rows
  rw [joinRows_get]
  rcases j with (x | i | i | i)
  · exact h x
  all_goals
    simp only [Sum.elim_inr, Function.comp_apply]
    rw [joinRows_get]
    simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, a, b, entry, fixed]
  · exact rangeRows_get ..
  · rw [joinRows_get]
    exact rangeRows_get ..
  · rw [joinRows_get]
    exact rangeRows_get ..

private def Allocated (p B : ℕ) (as : List ℕ) : Prop :=
  ∃ (r : Job p B as → ℕ) (l : Job p B as → Fin 3),
    Function.Injective (fun j => (r j, l j)) ∧
    (∀ x y : Piece B as, follows x y → r (.inl x) < r (.inl y)) ∧
    ∑ j, (finish (r j) - (entry j).1) ≤ budget p B as

private theorem calendar_iff (p B : ℕ) (as : List ℕ) :
    WellFormed (calendar p B as) ∧ O3UnitChainsNoWaitTotalTardinessFeasible (calendar p B as) ↔
      Allocated p B as := by
  obtain ⟨e, he, hs⟩ := positions p B as
  let a := rows p B as
  have next (j : Job p B as) (hj : (entry j).2 = true) :
      ∃ x y : Piece B as, j = .inl x ∧ follows x y := by
    cases j with
    | inr f => contradiction
    | inl x =>
      have ht : x.2.val + 1 < 2 * half B (as.get x.1) := of_decide_eq_true hj
      exact ⟨x, ⟨x.1, ⟨_, ht⟩⟩, rfl, rfl, rfl⟩
  have hw : WellFormed (calendar p B as) := by
    change ChainsWellFormed (a.map Prod.fst).length (links a)
    rw [List.length_map]
    apply links_wf
    intro i
    obtain ⟨j, rfl⟩ := e.surjective i
    rw [he]
    intro hj
    obtain ⟨x, y, rfl, hf⟩ := next j hj
    rw [← hs x y hf]
    exact (e (.inl y)).isLt
  rw [and_iff_right hw, feasible_iff_ticks]
  let u : Job p B as ≃ Fin (calendar p B as).1.length :=
    e.trans (finCongr (by simp [calendar]))
  have date (x : Job p B as) : (calendar p B as).1.get (u x) = (entry x).1 := by
    simp only [calendar, List.get_eq_getElem, List.getElem_map]
    exact congrArg Prod.fst (he x)
  have cost (r : Fin (calendar p B as).1.length → ℕ) :
      (∑ j, (finish (r j) - (calendar p B as).1.get j)) =
        ∑ j, (finish (r (u j)) - (entry j).1) := by
    rw [← Equiv.sum_comp u]
    simp only [date]
  constructor
  · rintro ⟨r, l, ⟨hi, hp⟩, hc⟩
    rw [cost] at hc
    refine ⟨r ∘ u, l ∘ u, hi.comp u.injective, ?_, hc⟩
    intro x y h
    apply hp
    apply mem_links.mpr
    refine ⟨(e (.inl x)).isLt, ?_, hs x y h⟩
    change ((rows p B as).get (e (.inl x))).2 = true
    rw [he]
    apply decide_eq_true
    rw [← h.2, h.1]
    exact y.2.isLt
  · rintro ⟨r, l, hi, hp, hc⟩
    refine ⟨r ∘ u.symm, l ∘ u.symm, ⟨hi.comp u.symm.injective, ?_⟩, ?_⟩
    · intro i j hij
      obtain ⟨x, rfl⟩ := u.surjective i
      obtain ⟨y, rfl⟩ := u.surjective j
      obtain ⟨_, hb, hy⟩ := mem_links.mp hij
      change ((rows p B as).get (e x)).2 = true at hb
      rw [he] at hb
      obtain ⟨v, w, rfl, hf⟩ := next x hb
      have : y = .inl w := e.injective (Fin.ext (hy.trans (hs v w hf).symm))
      subst y
      simpa using hp v w hf
    · rw [cost]
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      exact hc

-- Pair positions `i` and `i+h`. Strictly increasing ticks give a gap of at least `h`.
-- Equality at the first pair fixes the whole first half; the other pairs fix the rest.
private theorem chain_cost {h : ℕ} (hh : 0 < h) (T : ℕ) (r : Fin (2 * h) → ℕ)
    (step : ∀ i j : Fin (2 * h), j.val = i.val + 1 → r i < r j) :
    let total := (∑ i, finish (r i)) + 3 * h * h
    let cost := 2 * ∑ i, (finish (r i) - (line (3 * T) h i.val).1)
    total ≤ cost ∧ ((∀ i, r i < T) → (total = cost ↔ ∃ s, ∀ i, r i = s + i.val)) := by
  let t := fun i => if hi : i < 2 * h then r ⟨i, hi⟩ else 0
  have gap (i j : ℕ) (hij : i ≤ j) (hj : j < 2 * h) : t i + j ≤ t j + i := by
    induction j, hij using Nat.le_induction with
    | base => omega
    | succ j _ ih =>
      have hx : t j < t (j + 1) := by
        simp only [t, dite_eq_left hj, dite_eq_left (show j < 2 * h by omega)]
        exact step _ _ rfl
      specialize ih (by omega)
      omega
  have paired (f : ℕ → ℕ → ℕ) : (∑ i, f i.val (r i)) =
      ∑ i ∈ range h, (f i (t i) + f (h + i) (t (h + i))) := by
    calc
      _ = ∑ i ∈ range (2 * h), f i (t i) := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact sum_congr rfl fun i _ => by simp [t]
      _ = _ := by rw [two_mul, sum_range_add, sum_add_distrib]
  let left := fun i => finish (t i) + finish (t (h + i)) + 3 * h
  let right := fun i => 2 * ((finish (t i) - (line (3 * T) h i).1) +
    (finish (t (h + i)) - (line (3 * T) h (h + i)).1))
  have low : ∀ i ∈ range h, left i ≤ right i := by
    intro i hi
    have hi' := mem_range.mp hi
    have := gap i (h + i) (by omega) (by omega)
    simp only [left, right, line, finish, ite_eq_left hi', ite_eq_right (by omega : ¬h + i < h)]
    omega
  dsimp only
  rw [paired (fun _ v => finish v), paired (fun i v => finish v - (line (3 * T) h i).1),
    show 3 * h * h = ∑ _i ∈ range h, 3 * h by simp [Nat.mul_comm], ← sum_add_distrib, mul_sum]
  refine ⟨sum_le_sum low, fun bound => ?_⟩
  rw [sum_eq_sum_iff_of_le low]
  have tight (i : ℕ) (hi : i ∈ range h) : left i = right i ↔ t (h + i) = t i + h := by
    have hi' := mem_range.mp hi
    have hb : t i < T := by
      rw [show t i = r ⟨i, by omega⟩ from dite_eq_left (by omega)]
      apply bound
    simp only [left, right, line, finish, ite_eq_left hi', ite_eq_right (by omega : ¬h + i < h)]
    omega
  constructor
  · intro he
    have pairs (i : ℕ) (hi : i < h) := (tight i (mem_range.mpr hi)).mp (he i (mem_range.mpr hi))
    have h0 : t h = t 0 + h := by simpa using pairs 0 hh
    have first (i : ℕ) (hi : i < h) : t i = t 0 + i := by
      have := gap 0 i (by omega) (by omega)
      have := gap i h (by omega) (by omega)
      omega
    refine ⟨t 0, fun i => ?_⟩
    have hi : t i.val = r i := by simp [t]
    by_cases hl : i.val < h
    · rw [← hi, first _ hl]
    · have hp := pairs (i.val - h) (by omega)
      rw [Nat.add_sub_of_le (by omega : h ≤ i.val), first (i.val - h) (by omega)] at hp
      omega
  · rintro ⟨s, hs⟩ i hi
    apply (tight i hi).mpr
    have := mem_range.mp hi
    simp [t, show i < 2 * h by omega, show h + i < 2 * h by omega, hs]
    omega

private theorem barrier_lt {p B b : ℕ} (h : b < p) : barrier B b < p * span B := by
  have := Nat.mul_le_mul_right (span B) h
  rw [Nat.succ_mul] at this
  have : 0 < span B := by unfold span; omega
  unfold barrier
  omega

private theorem barrier_inj (B : ℕ) : Function.Injective (barrier B) := by
  intro a b he
  exact Nat.eq_of_mul_eq_mul_right (by unfold span; omega : 0 < span B) (Nat.add_right_cancel he)

private theorem range_sum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ x ∈ range n, f x := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, sum_range_succ, ih]

private theorem item_sum {p B : ℕ} {as : List ℕ} (hlen : as.length = 4 * p)
    (hs : as.sum = p * B) : (∑ i, 2 * half B (as.get i)) = p * (span B - 1) := by
  have h : ∑ i, as.get i = as.sum := by rw [← List.sum_ofFn, List.ofFn_get]
  simp only [half, ← mul_sum, sum_add_distrib, h, hs, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, hlen, span, Nat.add_sub_cancel]
  ring

-- The same bound proves soundness and completeness. We do not need to assume that
-- the numerator defining the budget is even.
private theorem tight_iff {p B : ℕ} {as : List ℕ} (hlen : as.length = 4 * p)
    (hs : as.sum = p * B) (r : Job p B as → ℕ) (l : Job p B as → Fin 3)
    (hi : Function.Injective (fun j => (r j, l j)))
    (hp : ∀ x y : Piece B as, follows x y → r (.inl x) < r (.inl y)) :
    (∑ j, (finish (r j) - (entry j).1)) ≤ budget p B as ↔
      (∀ j, r j < p * span B) ∧ (∀ f, r (.inr f) = fixed f) ∧
      ∀ i : Fin as.length, ∃ s, ∀ j, r (.inl ⟨i, j⟩) = s + j.val := by
  let T := p * span B
  let S := ∑ t ∈ range T, finish t
  let D := ∑ b ∈ range p, finish (barrier B b)
  let loss := fun i => 3 * half B (as.get i) * half B (as.get i)
  let c := fun i => finish (r i)
  let w := fun i => 2 * (c i - (entry i).1)
  have hn : Fintype.card (Job p B as) = 3 * T := by
    have ht : p * (span B - 1) + p = T := by
      unfold T span
      rw [Nat.add_sub_cancel, Nat.mul_succ p]
    simp only [Job, Filler, Piece, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin,
      item_sum hlen hs]
    unfold T at *
    omega
  have slots := slot_sum T r l hn hi
  let a := fun i => (∑ j, c (.inl ⟨i, j⟩)) + loss i
  let b := fun i => ∑ j, w (.inl ⟨i, j⟩)
  have chains (i) : a i ≤ b i ∧ ((∀ j, r (.inl ⟨i, j⟩) < T) →
      (a i = b i ↔ ∃ s, ∀ j, r (.inl ⟨i, j⟩) = s + j.val)) := by
    unfold b w
    rw [← mul_sum]
    exact chain_cost (h := half B (as.get i)) (by unfold half; omega) T
      (fun j => r (.inl ⟨i, j⟩)) (fun _ _ h => hp _ _ ⟨rfl, h⟩)
  let d := fun f => finish (fixed (p := p) (B := B) f)
  have fill (f) : c (.inr f) ≤ w (.inr f) + d f ∧
      (c (.inr f) = w (.inr f) + d f ↔ r (.inr f) = fixed f) := by
    simp only [w, c, entry, fillRow, d, finish]
    omega
  have dates : ∑ f, d f = S + (S + D) := by
    simp only [Filler, d, Fintype.sum_sum_type, fixed, S, D]
    rw [Fin.sum_univ_eq_sum_range finish, Fin.sum_univ_eq_sum_range
      (fun b => finish (barrier B b))]
  have hD : D ≤ S := by
    unfold D S
    rw [← sum_image (barrier_inj B).injOn (f := finish)]
    exact sum_le_sum_of_subset (image_subset_iff.mpr fun _ h => mem_range.mpr
      (barrier_lt (mem_range.mp h)))
  have hcost : budget p B as = (S + (∑ i, loss i) - D) / 2 := by
    simp only [budget, range_sum, sum_get_map as, Function.comp_apply, S, T, D, loss]
  have hA := fun i (_ : i ∈ univ) => (chains i).1
  have hF := fun f (_ : f ∈ univ) => (fill f).1
  have fa := sum_le_sum hA
  have ff := sum_le_sum hF
  have sums : (∑ i, a i) + ∑ f, c (.inr f) = (∑ j, c j) + ∑ i, loss i := by
    rw [Fintype.sum_sum_type c, Fintype.sum_sigma]
    simp only [a, sum_add_distrib]
    omega
  have costs : (∑ i, b i) + (∑ f, (w (.inr f) + d f)) =
      2 * (∑ j, (finish (r j) - (entry j).1)) + (S + (S + D)) := by
    rw [sum_add_distrib, dates, ← Nat.add_assoc, mul_sum]
    change _ = (∑ j, w j) + _
    rw [Fintype.sum_sum_type w, Fintype.sum_sigma]
  change 3 * S ≤ ∑ j, c j ∧ (3 * S = ∑ j, c j ↔ ∀ j, r j < T) at slots
  rw [hcost]
  constructor
  · intro h
    have full := slots.2.mp (by omega)
    have pin := (sum_eq_sum_iff_of_le hF).mp (by omega)
    have eq := (sum_eq_sum_iff_of_le hA).mp (by omega)
    exact ⟨full, fun f => (fill f).2.mp (pin f (mem_univ _)),
      fun i => ((chains i).2 fun _ => full _).mp (eq i (mem_univ _))⟩
  · rintro ⟨full, pin, eq⟩
    have := slots.2.mpr full
    have := (sum_eq_sum_iff_of_le hF).mpr fun f _ => (fill f).2.mpr (pin f)
    have := (sum_eq_sum_iff_of_le hA).mpr fun i _ => ((chains i).2 fun _ => full _).mpr (eq i)
    omega

-- In each tick the two permanent fillers leave at most one other job. The third
-- filler in a separator therefore excludes every item from that tick.
private theorem last_lane : ∀ a b c d : Fin 3,
    a ≠ b → c ≠ a → c ≠ b → d ≠ a → d ≠ b → c = d := by decide

private theorem windows {p B : ℕ} {as : List ℕ} (hlen : as.length = 4 * p)
    (hs : as.sum = p * B) (ha : Allocated p B as) :
    ∃ (bin : Fin as.length → Fin p) (s : Fin as.length → ℕ),
      Function.Injective (fun x : Piece B as => s x.1 + x.2.val) ∧
      ∀ i, (bin i).val * span B ≤ s i ∧ s i + 2 * half B (as.get i) ≤ barrier B (bin i).val := by
  obtain ⟨r, l, hi, hp, hc⟩ := ha
  obtain ⟨bound, pin, eq⟩ := (tight_iff hlen hs r l hi hp).mp hc
  choose s h using eq
  have unique (x : Piece B as) (y : Job p B as) (hy : r (.inl x) = r y)
      (h₁ : ∀ t, y ≠ .inr (.inl t)) (h₂ : ∀ t, y ≠ .inr (.inr (.inl t))) :
      Sum.inl x = y := by
    let t : Fin (p * span B) := ⟨_, bound (.inl x)⟩
    let u : Job p B as := .inr (.inl t)
    let v : Job p B as := .inr (.inr (.inl t))
    have hu : r u = r (.inl x) := pin (.inl t)
    have hv : r v = r (.inl x) := pin (.inr (.inl t))
    have diff {i j} (hr : r i = r j) (hne : i ≠ j) : l i ≠ l j :=
      fun he => hne (hi (Prod.ext hr he))
    exact hi (Prod.ext hy (last_lane (l u) (l v) _ _ (diff (hu.trans hv.symm) (by simp [u, v]))
      (diff hu.symm (by simp [u])) (diff hv.symm (by simp [v]))
      (diff (hy.symm.trans hu.symm) (h₁ t)) (diff (hy.symm.trans hv.symm) (h₂ t))))
  have hpos : 0 < span B := by unfold span; omega
  have lt (i) : s i / span B < p := by
    let j : Fin (2 * half B (as.get i)) := ⟨0, by unfold half; omega⟩
    have ht := bound (.inl ⟨i, j⟩)
    rw [h] at ht
    exact (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
  let bin : Fin as.length → Fin p := fun i => ⟨_, lt i⟩
  refine ⟨bin, s, ?_, fun i => ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ he
    apply Sum.inl.inj (unique ⟨i, a⟩ (.inl ⟨j, b⟩) ?_ (by simp) (by simp))
    rw [h, h]
    exact he
  · have lo : (bin i).val * span B ≤ s i := (Nat.le_div_iff_mul_le hpos).mp le_rfl
    have top : s i < ((bin i).val + 1) * span B := (Nat.div_lt_iff_lt_mul hpos).mp
      (Nat.lt_succ_self _)
    rw [Nat.succ_mul] at top
    have le : s i ≤ barrier B (bin i).val := by unfold barrier; omega
    refine ⟨lo, ?_⟩
    by_contra! bad
    let j : Fin (2 * half B (as.get i)) := ⟨barrier B (bin i).val - s i, by omega⟩
    have he : r (.inl ⟨i, j⟩) = r (.inr (.inr (.inr (bin i)))) := by
      rw [h, pin]
      exact Nat.add_sub_of_le le
    have := unique ⟨i, j⟩ _ he (by simp) (by simp)
    contradiction

private theorem exact_of_allocated {p B : ℕ} {as : List ℕ} (hlen : as.length = 4 * p)
    (hs : as.sum = p * B) (ha : Allocated p B as) : ExactFourBin p B as := by
  obtain ⟨bin, s, inj, bounds⟩ := windows hlen hs ha
  let family := fun q => univ.filter fun i => bin i = q
  let len := fun i => 2 * half B (as.get i)
  have capacity (q : Fin p) : (∑ i ∈ family q, len i) ≤ span B - 1 := by
    let jobs : Finset (Piece B as) := (family q).sigma fun _ => univ
    have sub : ∀ x ∈ jobs, s x.1 + x.2.val ∈ Ico (q.val * span B) (barrier B q.val) := by
      rintro ⟨i, j⟩ hij
      have he : bin i = q := (mem_filter.mp (mem_sigma.mp hij).1).2
      subst q
      obtain ⟨lo, hi⟩ := bounds i
      exact mem_Ico.mpr ⟨lo.trans (Nat.le_add_right ..), (Nat.add_lt_add_left j.isLt _).trans_le hi⟩
    have := card_le_card_of_injOn (fun x : Piece B as => s x.1 + x.2.val) sub inj.injOn
    simpa only [jobs, card_sigma, card_univ, Fintype.card_fin, Nat.card_Ico, barrier,
      Nat.add_sub_cancel_left, len] using this
  have full (q) : (∑ i ∈ family q, len i) = span B - 1 := by
    apply (sum_eq_sum_iff_of_le (fun q (_ : q ∈ univ) => capacity q)).mp _ q (mem_univ _)
    unfold family len
    rw [sum_fiberwise, item_sum hlen hs]
    simp
  have load (q) : (∑ i ∈ family q, as.get i) + (family q).card * (B + 1) = 5 * B + 4 := by
    have h := full q
    simp only [len, half, ← mul_sum, sum_add_distrib, sum_const, smul_eq_mul,
      span, Nat.add_sub_cancel] at h
    rw [Nat.mul_succ (family q).card]
    omega
  have few (q) : (family q).card ≤ 4 := by
    by_contra! h
    have := Nat.mul_le_mul_right (B + 1) h
    have := load q
    omega
  have four (q) : (family q).card = 4 := by
    apply (sum_eq_sum_iff_of_le (fun q (_ : q ∈ univ) => few q)).mp _ q (mem_univ _)
    simpa [family, hlen, Nat.mul_comm] using sum_fiberwise univ bin (fun _ => (1 : ℕ))
  refine ⟨bin, four, fun q => ?_⟩
  have := load q
  rw [four] at this
  change (∑ i ∈ family q, as.get i) = B
  omega

private def lane {p B : ℕ} : Filler p B → Fin 3
  | .inl _ => 1
  | .inr (.inl _) => 2
  | .inr (.inr _) => 0

private theorem allocated_of_exact {p B : ℕ} {as : List ℕ} (hlen : as.length = 4 * p)
    (hs : as.sum = p * B) (ha : ExactFourBin p B as) : Allocated p B as := by
  obtain ⟨bin, four, load⟩ := ha
  let family := fun q => univ.filter fun i => bin i = q
  let len := fun i => 2 * half B (as.get i)
  let prior := fun i => (family (bin i)).filter (· < i)
  let before := fun i => ∑ k ∈ prior i, len k
  let s := fun i => (bin i).val * span B + before i
  let t := fun x : Piece B as => s x.1 + x.2.val
  have full (q) : (∑ i ∈ family q, len i) = span B - 1 := by
    simp only [family, len, half, ← mul_sum, sum_add_distrib, load, four, sum_const, smul_eq_mul,
      span, Nat.add_sub_cancel]
    omega
  have prefix_le (i) (a : Finset (Fin as.length)) (h : insert i (prior i) ⊆ a) :
      before i + len i ≤ ∑ k ∈ a, len k := by
    have hni : i ∉ prior i := by simp [prior]
    rw [Nat.add_comm, ← sum_insert hni]
    exact sum_le_sum_of_subset h
  have inside (x : Piece B as) :
      (bin x.1).val * span B ≤ t x ∧ t x < barrier B (bin x.1).val := by
    have h := prefix_le x.1 (family (bin x.1))
      (insert_subset (by simp [family]) (filter_subset ..))
    rw [full] at h
    have hj : x.2.val < len x.1 := x.2.isLt
    unfold t s barrier
    omega
  have cell (b r : ℕ) (h : b * span B ≤ r) (h' : r ≤ barrier B b) : r / span B = b := by
    have : 0 < span B := by unfold span; omega
    apply Nat.div_eq_of_lt_le h
    rw [Nat.succ_mul]
    unfold barrier at h'
    omega
  have index (x) := cell _ _ (inside x).1 (inside x).2.le
  have sep (x y : Piece B as) (he : bin x.1 = bin y.1) (hlt : x.1 < y.1) : t x < t y := by
    have h := prefix_le x.1 (prior y.1) (by
      apply insert_subset
      · simp [prior, family, he, hlt]
      · intro z hz
        obtain ⟨hm, hz⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨he ▸ hm, hz.trans hlt⟩)
    change _ ≤ before y.1 at h
    have hj : x.2.val < len x.1 := x.2.isLt
    unfold t s
    rw [he]
    omega
  have inj : Function.Injective t := by
    intro x y he
    have hb : bin x.1 = bin y.1 := Fin.ext ((index x).symm.trans (he ▸ index y))
    have h : x.1 = y.1 := le_antisymm (le_of_not_gt fun h => (sep y x hb.symm h).ne he.symm)
      (le_of_not_gt fun h => (sep x y hb h).ne he)
    rcases x with ⟨i, u⟩
    rcases y with ⟨j, v⟩
    change i = j at h
    subst j
    have : u = v := Fin.ext (Nat.add_left_cancel he)
    subst v
    rfl
  have avoid (x : Piece B as) (b : Fin p) : t x ≠ barrier B b.val := by
    intro he
    have hu := index x
    rw [he, cell b.val (barrier B b.val) (Nat.le_add_right ..) le_rfl] at hu
    exact (inside x).2.ne (by rw [← hu]; exact he)
  let r : Job p B as → ℕ := Sum.elim t fixed
  let l : Job p B as → Fin 3 := Sum.elim (fun _ => 0) lane
  have hi : Function.Injective (fun j => (r j, l j)) := by
    rintro (x | i | i | i) (y | j | j | j) <;>
      simp [r, l, lane, fixed, inj.eq_iff, avoid, Ne.symm (avoid _ _),
        (barrier_inj B).eq_iff, Fin.val_inj]
  have hp : ∀ x y : Piece B as, follows x y → r (.inl x) < r (.inl y) := by
    intro x y h
    change t x < t y
    unfold t
    rw [h.2, congrArg s h.1]
    omega
  refine ⟨r, l, hi, hp, (tight_iff hlen hs r l hi hp).mpr ⟨?_, fun _ => rfl, fun i =>
    ⟨s i, fun _ => rfl⟩⟩⟩
  rintro (x | i | i | i)
  · exact (inside x).2.trans (barrier_lt (bin x.1).isLt)
  · exact i.isLt
  · exact i.isLt
  · exact barrier_lt i.isLt

/-! ### Coordinate counts for the public coloring-to-packing construction -/

private theorem sum_blocks (m n : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range m, ∑ j ∈ range n, f (i * n + j)) = ∑ k ∈ range (m * n), f k := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add]

private def grid (n e v c : ℕ) := 3 * (e * n + v) + c
private def base (n m e : ℕ) := 3 * n * m + e * (n + 1)
private def low (n m : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range (3 * n * m), f i
private def high (n m : ℕ) (f : ℕ → ℕ) :=
  ∑ i ∈ range (m * (n + 1)), f (3 * n * m + i)

private theorem low_grid (n m : ℕ) (f : ℕ → ℕ) :
    (∑ v ∈ range n, ∑ e ∈ range m, f (grid n e v 0)) +
    (∑ v ∈ range n, ∑ e ∈ range m, f (grid n e v 1)) +
    (∑ v ∈ range n, ∑ e ∈ range m, f (grid n e v 2)) = low n m f := by
  unfold low
  rw [show 3 * n * m = m * n * 3 by ring, ← sum_blocks, ← sum_blocks m n, sum_comm (s := range m)]
  simp only [show 3 = 2 + 1 from rfl, sum_range_succ, sum_range_zero, zero_add, grid,
    sum_add_distrib, Nat.mul_comm 3, Nat.add_zero]

private theorem high_grid (n m : ℕ) (f : ℕ → ℕ) :
    (∑ e ∈ range m, ∑ i ∈ range (n + 1), f (base n m e + i)) = high n m f := by
  unfold high
  rw [← sum_blocks]
  simp only [base, Nat.add_assoc]

private theorem cyclic (m : ℕ) (f : ℕ → ℕ) :
    (∑ e ∈ range m, f ((e + 1) % m)) = ∑ e ∈ range m, f e := by
  cases m with
  | zero => simp
  | succ m =>
    rw [sum_range_succ, sum_range_succ' f, Nat.mod_self]
    congr 1
    exact sum_congr rfl fun i hi => by rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ (mem_range.mp hi))]

private def px (u v w : ℕ) : ℕ :=
  if w = u then 0 else if w = v then 1 else 3 + dummyRank u v w

private def py (u v w c : ℕ) : ℕ :=
  if w = u then c else if w = v then c else 3 + dummyRank u v w

-- The two endpoint ports take places zero and one; the free port takes place two.
private theorem port_sum {n u v : ℕ} (hu : u < n) (hv : v < n) (hne : u ≠ v) (f : ℕ → ℕ) :
    (∑ w ∈ range n, f (px u v w)) + f 2 = ∑ i ∈ range (n + 1), f i := by
  let g := fun w => if w = n then 2 else px u v w
  have sub : (range (n + 1)).image g ⊆ range (n + 1) := by
    rw [image_subset_iff]
    intro i hi
    simp only [mem_range, g, px, dummyRank] at *
    split_ifs <;> omega
  have inj : Set.InjOn g (range (n + 1)) := by
    intro i hi j hj he
    have hx (x) : px u v x ≠ 2 := by unfold px; split_ifs <;> omega
    unfold g at he
    split_ifs at he with h₁ h₂
    · exact h₁.trans h₂.symm
    · exact (hx _ he.symm).elim
    · exact (hx _ he).elim
    · unfold px at he
      split_ifs at he <;> try omega
      unfold dummyRank at he
      split_ifs at he <;> omega
  have eq := eq_of_subset_of_card_le sub (card_image_of_injOn inj).ge
  conv_rhs => rw [← eq, sum_image inj, sum_range_succ]
  simp only [g, ↓reduceIte]
  congr 1
  exact sum_congr rfl fun i hi => by simp [(mem_range.mp hi).ne]

private theorem port_y_sum {n u v : ℕ} (hu : u < n) (hv : v < n) (hne : u ≠ v) (f : ℕ → ℕ) :
    (∑ w ∈ range n, f (py u v w 0)) + (∑ w ∈ range n, f (py u v w 1)) +
    (∑ w ∈ range n, f (py u v w 2)) + (f 0 + f 1 + f 2) = 3 * ∑ i ∈ range (n + 1), f i := by
  have h (c : ℕ) : (∑ w ∈ range n, f (py u v w c)) + (f 0 + f 1) =
      (∑ w ∈ range n, f (px u v w)) + (f c + f c) := by
    have pair (a b : ℕ) : (∑ w ∈ range n, ((if w = u then a else 0) +
        (if w = v then b else 0))) = a + b := by simp [sum_add_distrib, hu, hv]
    rw [← pair (f 0) (f 1), ← pair (f c) (f c), ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    by_cases h₁ : w = u
    · simp [py, px, h₁, hne, Nat.add_comm]
    · by_cases h₂ : w = v <;> simp [py, px, h₁, h₂, hne.symm, Nat.add_comm]
  have := h 0
  have := h 1
  have := h 2
  have := port_sum hu hv hne f
  omega

private abbrev Edges := List (ℕ × ℕ)
private abbrev Triple := ℕ × ℕ × ℕ

private def portX (n : ℕ) (es : Edges) (e w : ℕ) : ℕ :=
  let uv := es.getD e (0, 0)
  base n es.length e + px uv.1 uv.2 w

private def portY (n : ℕ) (es : Edges) (e w c : ℕ) : ℕ :=
  let uv := es.getD e (0, 0)
  base n es.length e + py uv.1 uv.2 w c

private def wt (f g h : ℕ → ℕ) := fun t : Triple => f t.1 + g t.2.1 + h t.2.2

private theorem grid_sum (n m : ℕ) (t : ℕ → ℕ → Triple) (w : Triple → ℕ) :
    (((List.range n).flatMap fun v => (List.range m).map (t v)).map w).sum =
      ∑ v ∈ range n, ∑ e ∈ range m, w (t v e) := by
  simp only [List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map,
    Function.comp_def, range_sum]

private theorem weight_port (n : ℕ) (es : Edges) (c : ℕ) (f g h : ℕ → ℕ) :
    ((portTriples n es c).map (wt f g h)).sum = ∑ v ∈ range n, ∑ e ∈ range es.length,
      (f (portX n es e v) + g (portY n es e v c) + h (grid n e v c)) := by
  unfold portTriples
  rw [grid_sum]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro e _
  simp only [wt, portX, portY, px, py, grid, base]
  split_ifs <;> simp [Nat.add_assoc]

private theorem weight_absorb (n m c : ℕ) (f g h : ℕ → ℕ) :
    ((absorbTriples n m c).map (wt f g h)).sum = ∑ v ∈ range n, ∑ e ∈ range m,
      (f (grid n e v c) + g (grid n e v c) + h (grid n e v c)) := by
  unfold absorbTriples
  rw [grid_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [wt, sum_add_distrib, grid]
  rw [cyclic m (fun i => g (3 * (i * n + v) + c))]

private theorem weight_high (n : ℕ) (es : Edges)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (f g h : ℕ → ℕ) :
    let m := es.length
    let a := base n m
    3 * (∑ e ∈ range m, f (a e + 2)) +
    (∑ e ∈ range m, g (a e + 0)) + (∑ e ∈ range m, g (a e + 1)) +
    (∑ e ∈ range m, g (a e + 2)) + 3 * (∑ e ∈ range m, h (a e + n)) +
    3 * (∑ v ∈ range n, ∑ e ∈ range m, h (a e + v)) +
    3 * (∑ v ∈ range n, ∑ e ∈ range m, f (portX n es e v)) +
    (∑ v ∈ range n, ∑ e ∈ range m, g (portY n es e v 0)) +
    (∑ v ∈ range n, ∑ e ∈ range m, g (portY n es e v 1)) +
    (∑ v ∈ range n, ∑ e ∈ range m, g (portY n es e v 2)) =
      3 * (high n m f + high n m g + high n m h) := by
  intro m a
  rw [← high_grid, ← high_grid n m g, ← high_grid n m h]
  simp only [sum_comm (s := range n) (t := range m), mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro e hem
  let uv := es.getD e (0, 0)
  have huv := he uv (by
    dsimp only [uv]
    rw [List.getD_eq_getElem _ _ (mem_range.mp hem)]
    exact List.getElem_mem _)
  have hx := port_sum huv.1 huv.2.1 huv.2.2 (fun i => f (a e + i))
  have hy := port_y_sum huv.1 huv.2.1 huv.2.2 (fun i => g (a e + i))
  have hz := sum_range_succ (fun i => h (a e + i)) n
  simp only [sum_add_distrib, ← mul_sum, portX, portY, uv, a, m] at hx hy hz ⊢
  omega

private theorem weight_triples (n : ℕ) (es : Edges)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (f g h : ℕ → ℕ) :
    let m := es.length
    ((colorTriples n es).map (wt f g h)).sum =
      2 * (low n m f + low n m g + low n m h) + 3 * (high n m f + high n m g + high n m h) := by
  intro m
  have hf (c) : ((freeTriples n m c).map (wt f g h)).sum = ∑ e ∈ range m,
      (f (base n m e + 2) + g (base n m e + c) + h (base n m e + n)) := by
    rw [freeTriples, List.map_map, range_sum]
    rfl
  have hp (c) : ((passTriples n m c).map (wt f g h)).sum = ∑ v ∈ range n, ∑ e ∈ range m,
      (f (grid n e v c) + g (grid n e v c) + h (base n m e + v)) := by
    rw [passTriples, grid_sum]
    rfl
  have high_eq := weight_high n es he f g h
  have h₁ := low_grid n m f
  have h₂ := low_grid n m g
  have h₃ := low_grid n m h
  simp only [colorTriples, List.map_append, List.sum_append, hf, hp, weight_absorb, weight_port,
    sum_add_distrib, m] at high_eq h₁ h₂ h₃ ⊢
  omega

private def bins (n m : ℕ) := (9 * n + 3) * m
private def targetSize (n m : ℕ) := binTarget ((4 * n + 1) * m)

private theorem counts (n m : ℕ) (ts : List Triple) (c : Triple → ℕ)
    (hw : ∀ f, (ts.map (f ∘ c)).sum = 2 * low n m f + 3 * high n m f) :
    let q := (4 * n + 1) * m
    ts.length = bins n m ∧ (∀ t ∈ ts, c t < q) ∧
    ∀ i < q, (ts.filter fun t => decide (c t = i)).length = if i < 3 * n * m then 2 else 3 := by
  intro q
  have count (i : ℕ) : (ts.filter fun t => decide (c t = i)).length =
      if i < q then (if i < 3 * n * m then 2 else 3) else 0 := by
    let f := fun x : ℕ => if x = i then 1 else 0
    have h : (ts.filter fun t => decide (c t = i)).length = (ts.map (f ∘ c)).sum := by
      clear hw
      induction ts with
      | nil => rfl
      | cons t ts ih => by_cases he : c t = i <;> simp [he, ih, f, Nat.add_comm]
    have hl : low n m f = if i < 3 * n * m then 1 else 0 := by simp [low, f]
    have ha : low n m f + high n m f = if i < q then 1 else 0 := by
      unfold low high
      rw [← sum_range_add, show 3 * n * m + m * (n + 1) = q by unfold q; ring]
      simp [f]
    rw [h, hw]
    split_ifs at * <;> omega
  refine ⟨?_, ?_, fun i hi => (count i).trans (ite_eq_left hi)⟩
  · have h : ts.length = 2 * (3 * n * m) + 3 * (m * (n + 1)) := by
      simpa [low, high, Function.comp_def, List.map_const', List.sum_replicate] using
        hw (fun _ => 1)
    unfold bins
    rw [h]
    ring
  · intro t ht
    by_contra! hn
    have h := count (c t)
    rw [ite_eq_right hn.not_gt, List.length_eq_zero_iff] at h
    have ht' : t ∈ ts.filter (fun s => decide (c s = c t)) := by simp [ht]
    rw [h] at ht'
    contradiction

private theorem from_color (n : ℕ) (es : Edges) (hn : 3 ≤ n) (hm : 1 ≤ es.length)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    let p := bins n es.length
    let B := targetSize n es.length
    let as := colorItems n es
    as.sum = p * B ∧ ((edgeGraph n es).Colorable 3 ↔
      WellFormed (calendar p B as) ∧
        O3UnitChainsNoWaitTotalTardinessFeasible (calendar p B as)) := by
  intro p B as
  let q := (4 * n + 1) * es.length
  let cut := 3 * n * es.length
  let ts := colorTriples n es
  obtain ⟨hl, hx, hmx⟩ := counts n es.length ts Prod.fst fun f => by
    have hw : wt f 0 0 = f ∘ Prod.fst := by funext t; simp [wt]
    simpa [hw, low, high, ts] using weight_triples n es he f 0 0
  obtain ⟨-, hy, hmy⟩ := counts n es.length ts (fun t => t.2.1) fun f => by
    have hw : wt 0 f 0 = f ∘ (fun t : Triple => t.2.1) := by funext t; simp [wt]
    simpa [hw, low, high, ts] using weight_triples n es he 0 f 0
  obtain ⟨-, hz, hmz⟩ := counts n es.length ts (fun t => t.2.2) fun f => by
    have hw : wt 0 0 f = f ∘ (fun t : Triple => t.2.2) := by funext t; simp [wt]
    simpa [hw, low, high, ts] using weight_triples n es he 0 0 f
  have hw : ∀ t ∈ ts, t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q :=
    fun t ht => ⟨hx t ht, hy t ht, hz t ht⟩
  have hq : 1 ≤ q := Nat.mul_pos (by omega) hm
  have hc : cut ≤ q := Nat.mul_le_mul_right _ (by omega : 3 * n ≤ 4 * n + 1)
  have hp : ts.length = 3 * q - cut := by
    rw [hl, show 3 * q = bins n es.length + cut by unfold bins q cut; ring, Nat.add_sub_cancel]
  have size := (fourBinItems_length_and_pos q cut ts hq hc hp).1
  have total := fourBinItems_sum q cut ts hq hc hp hw hmx hmy hmz
  have iff := (colorable_iff_threeDM n es hn hm he).trans
    (threeDM_iff_exactFourBin q cut ts hq hw hmx hmy hmz)
  rw [hl] at size total iff
  rw [calendar_iff]
  exact ⟨total, iff.trans ⟨allocated_of_exact size total, exact_of_allocated size total⟩⟩

/-! ### Polynomial-time construction on bit strings -/

open BinaryNatArith
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

section

variable {α : Type} [MetaMathlibExt.BitstringEncoding α] {a b : α → ℕ}

open PolyRaw (natAdd natMul natSub)

private theorem ltR (ha : PolyRaw a) (hb : PolyRaw b) : PolyRaw (fun x => decide (a x < b x)) :=
  (ha.pair hb).comp .natLt

private theorem eqR (ha : PolyRaw a) (hb : PolyRaw b) : PolyRaw (fun x => decide (a x = b x)) :=
  (ha.pair hb).comp .natEq

private theorem minR (ha : PolyRaw a) (hb : PolyRaw b) : PolyRaw (fun x => min (a x) (b x)) :=
  (PolyRaw.ite ((ha.pair hb).comp natLe_raw) ha hb).congr fun x => by simp [Nat.min_def]

-- Besides a binary computation, maintain the ability to enumerate up to a value.
-- This is closed under products by a nested list traversal, and downwards by
-- the output length bound of the enumerator.
private def Small (a : α → ℕ) := PolyRaw (fun x => List.range (a x))

private theorem Small.const (n : ℕ) : Small (fun _ : α => n) := PolyRaw.const (List.range n)

private theorem Small.raw (ha : Small a) : PolyRaw a :=
  (PolyRaw.comp ha PolyRaw.length).congr fun _ => List.length_range

private theorem Small.add (ha : Small a) (hb : Small b) : Small (fun x => a x + b x) :=
  ((PolyRaw.append ha hb).comp .rangeLength).congr fun _ => by simp

private theorem Small.mul (ha : Small a) (hb : Small b) : Small (fun x => a x * b x) := by
  have h := PolyRaw.listFlatMap (f := fun x _ => List.range (b x)) ha (PolyRaw.fst.comp hb)
  exact (h.comp .rangeLength).congr fun _ => by
    simp [List.length_flatMap, List.map_const', List.sum_replicate]

private theorem Small.lower (ha : Small a) (hb : PolyRaw b) (hle : ∀ x, b x ≤ a x) : Small b := by
  obtain ⟨F, hF, hFe⟩ := ha
  obtain ⟨q, hq⟩ := IsPolyTime.length_bound hF
  refine PolyRaw.range hb q fun x => ?_
  have h := hq (bitEncode x)
  rw [hFe] at h
  exact (hle x).trans ((by simpa using PolyRaw.length_le_encode_list (List.range (a x)) :
    a x ≤ (bitEncode (List.range (a x))).length).trans h)

private theorem Small.sub (ha : Small a) (hb : Small b) : Small (fun x => a x - b x) :=
  ha.lower (natSub ha.raw hb.raw) fun _ => Nat.sub_le ..

private theorem Small.lift {β : Type} [MetaMathlibExt.BitstringEncoding β] (ha : Small a) :
    Small (fun x : α × β => a x.1) := PolyRaw.fst.comp ha

private theorem sumR : PolyRaw (fun l : List ℕ => l.sum) := by
  have step : PolyRaw (fun p : ℕ × ℕ => p.1 + p.2) := natAdd_raw
  have h := PolyRaw.foldl step Polynomial.X (fun c l => by
    have h := Partition.sum_encoding_length_le (c :: l)
    rw [PolyRaw.encode_cons, List.sum_eq_foldl, List.foldl_cons, Nat.zero_add] at h
    rw [Polynomial.eval_X, PolyRaw.encode_pair]
    exact h)
  exact ((PolyRaw.pair (.const 0) .id).comp h).congr fun _ => List.sum_eq_foldl.symm

private theorem binValR {q u v w y z : α → ℕ} (hq : PolyRaw q) (hu : PolyRaw u)
    (hv : PolyRaw v) (hw : PolyRaw w) (hy : PolyRaw y) (hz : PolyRaw z) :
    PolyRaw (fun x => binVal (q x) (u x) (v x) (w x) (y x) (z x)) := by
  have hr := natMul (.const 4) hq
  have hr₂ := natMul hr hr
  have hr₃ := natMul hr₂ hr
  refine (natAdd (natAdd (natAdd (natAdd (natMul hu (natMul (.const 9) hr₃))
    (natMul hv (natMul (.const 9) hr₂))) (natMul hw (natMul (.const 9) hr)))
    (natMul hy (.const 9))) hz).congr fun x => ?_
  simp [binVal, pow_succ]

private theorem smallTarget (ha : Small a) : Small (fun x => binTarget (a x)) := by
  have hr := (Small.const 4).mul ha
  have hr₂ := hr.mul hr
  have hr₃ := hr₂.mul hr
  have ht := ha.sub (.const 1)
  have h := (((((Small.const 85).mul ((Small.const 9).mul hr₃)).add
    (ht.mul ((Small.const 9).mul hr₂))).add (ht.mul ((Small.const 9).mul hr))).add
    (ht.mul (.const 9))).add (.const 5)
  exact PolyRaw.congr h fun _ => by simp [binTarget, binVal, pow_succ]

private theorem digit_rows {q cut : α → ℕ} (hq : Small q) (hc : PolyRaw cut)
    {u v : ℕ → ℕ → ℕ}
    (hu : PolyRaw (fun x : α × ℕ => u (q x.1) x.2))
    (hv : PolyRaw (fun x : α × ℕ => v (q x.1) x.2)) :
    PolyRaw (fun x => (List.range (q x)).flatMap fun i =>
      if i < cut x then [u (q x) i, v (q x) i] else [u (q x) i, v (q x) i, v (q x) i]) := by
  refine PolyRaw.listFlatMap (f := fun x i => if i < cut x then [u (q x) i, v (q x) i]
    else [u (q x) i, v (q x) i, v (q x) i]) hq ?_
  exact (PolyRaw.ite (ltR .snd (.comp .fst hc)) (hu.cons hv.singleton)
    (hu.cons (hv.cons hv.singleton))).congr fun _ => by simp

private theorem itemsR {q cut : α → ℕ} {ts : α → List Triple}
    (hq : Small q) (hc : PolyRaw cut) (ht : PolyRaw ts) :
    PolyRaw (fun x => fourBinItems (q x) (cut x) (ts x)) := by
  have q' : PolyRaw (fun x : α × ℕ => q x.1) := .comp .fst hq.raw
  have d := natSub (natSub q' (.const 1)) .snd
  have hx (k : ℕ) := binValR q' (.const 1) (.const 0) (.const 0) d (.const k)
  have hy (k : ℕ) := binValR q' (.const 4) (.const 0) d (.const 0) (.const k)
  have hz (k : ℕ) := binValR q' (.const 16) d (.const 0) (.const 0) (.const k)
  have tx : PolyRaw (fun x => xItems (q x) (cut x)) := digit_rows
    (u := fun a i => binVal a 1 0 0 (a - 1 - i) 2)
    (v := fun a i => binVal a 1 0 0 (a - 1 - i) 1) hq hc (hx 2) (hx 1)
  have ty : PolyRaw (fun x => yItems (q x) (cut x)) := digit_rows
    (u := fun a i => binVal a 4 0 (a - 1 - i) 0 2)
    (v := fun a i => binVal a 4 0 (a - 1 - i) 0 1) hq hc (hy 2) (hy 1)
  have tz : PolyRaw (fun x => zItems (q x) (cut x)) := digit_rows
    (u := fun a i => binVal a 16 (a - 1 - i) 0 0 0)
    (v := fun a i => binVal a 16 (a - 1 - i) 0 0 2) hq hc (hz 0) (hz 2)
  have yz : PolyRaw (fun x : α × Triple => x.2.2) := .comp .snd .snd
  have tt : PolyRaw (fun x => tItems (q x) (ts x)) :=
    PolyRaw.listMap (f := fun x (t : Triple) => binVal (q x) 64 t.2.2 t.2.1 t.1 1) ht
      (binValR (.comp .fst hq.raw) (.const 64) (yz.comp .snd) (yz.comp .fst)
        (.comp .snd .fst) (.const 1))
  exact ((tx.append ty).append tz).append tt

private theorem raw_grid {n e v : α → ℕ} (hn : PolyRaw n) (he : PolyRaw e)
    (hv : PolyRaw v) (c : ℕ) : PolyRaw (fun x => grid (n x) (e x) (v x) c) :=
  natAdd (natMul (.const 3) (natAdd (natMul he hn) hv)) (.const c)

private theorem raw_base {n m e : α → ℕ} (hn : PolyRaw n) (hm : PolyRaw m)
    (he : PolyRaw e) : PolyRaw (fun x => base (n x) (m x) (e x)) :=
  natAdd (natMul (natMul (.const 3) hn) hm) (natMul he (natAdd hn (.const 1)))

private theorem raw_rect {n m : α → ℕ} (hn : Small n) (hm : Small m)
    (f : α → ℕ → ℕ → Triple)
    (hf : PolyRaw (fun x : (α × ℕ) × ℕ => f x.1.1 x.1.2 x.2)) :
    PolyRaw (fun x => (List.range (n x)).flatMap fun v => (List.range (m x)).map (f x v)) :=
  PolyRaw.listFlatMap (f := fun x v => (List.range (m x)).map (f x v)) hn
    (PolyRaw.listMap (f := fun x => f x.1 x.2) hm.lift hf)

private theorem raw_port {n : α → ℕ} {es : α → Edges} (hn : Small n) (he : PolyRaw es)
    (c : ℕ) : PolyRaw (fun x => portTriples (n x) (es x) c) := by
  let port := fun (x : α) (v : ℕ) (z : (ℕ × ℕ) × ℕ) =>
    let a := base (n x) (es x).length z.2
    let b := grid (n x) z.2 v c
    let u := z.1.1
    let w := z.1.2
    if v = u then (a, a + c, b)
    else if v = w then (a + 1, a + c, b)
    else (a + 3 + dummyRank u w v, a + 3 + dummyRank u w v, b)
  let X := (α × ℕ) × (ℕ × ℕ) × ℕ
  have hn' : PolyRaw (fun x : X => n x.1.1) := .comp (.comp .fst .fst) hn.raw
  have hm' : PolyRaw (fun x : X => (es x.1.1).length) :=
    PolyRaw.fst.comp (PolyRaw.fst.comp (he.comp .length))
  have hv : PolyRaw (fun x : X => x.1.2) := .comp .fst .snd
  have hi : PolyRaw (fun x : X => x.2.2) := .comp .snd .snd
  have uv : PolyRaw (fun x : X => x.2.1) := .comp .snd .fst
  have hu := uv.comp PolyRaw.fst
  have hw := uv.comp PolyRaw.snd
  have ha := raw_base hn' hm' hi
  have hb := raw_grid hn' hi hv c
  have hd := natSub (natSub hv (PolyRaw.ite (ltR hu hv) (.const 1) (.const 0)))
    (PolyRaw.ite (ltR hw hv) (.const 1) (.const 0))
  have hd' := natAdd (natAdd ha (.const 3)) hd
  have hp : PolyRaw (fun x : X => port x.1.1 x.1.2 x.2) := by
    have hcb := (natAdd ha (.const c)).pair hb
    exact (PolyRaw.ite (eqR hv hu) (ha.pair hcb)
      (PolyRaw.ite (eqR hv hw) ((natAdd ha (.const 1)).pair hcb)
        (hd'.pair (hd'.pair hb)))).congr fun _ => by simp [port, dummyRank]
  have h := PolyRaw.listFlatMap (f := fun x v => (es x).zipIdx.map (port x v)) hn
    (PolyRaw.listMapIdx (f := fun x => port x.1 x.2) (PolyRaw.fst.comp he) hp)
  refine h.congr fun x => List.flatMap_congr fun v _ => ?_
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  have hi : i < (es x).length := by simpa using h₁
  simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_range, Nat.zero_add, port,
    List.getD_eq_getElem _ _ hi, grid, base]

private theorem triplesR {n : α → ℕ} {es : α → Edges} (hn : Small n) (he : PolyRaw es) :
    PolyRaw (fun x => colorTriples (n x) (es x)) := by
  have hm : Small (fun x => (es x).length) := he.comp .rangeLength
  have hf (c) : PolyRaw (fun x => freeTriples (n x) (es x).length c) := by
    have n' : PolyRaw (fun x : α × ℕ => n x.1) := .comp .fst hn.raw
    have a := raw_base n' (.comp .fst hm.raw) .snd
    exact PolyRaw.listMap (f := fun x e =>
      (base (n x) (es x).length e + 2, base (n x) (es x).length e + c,
        base (n x) (es x).length e + n x)) hm
      ((natAdd a (.const 2)).pair ((natAdd a (.const c)).pair (natAdd a n')))
  let X := (α × ℕ) × ℕ
  have n' : PolyRaw (fun x : X => n x.1.1) := .comp (.comp .fst .fst) hn.raw
  have m' : PolyRaw (fun x : X => (es x.1.1).length) :=
    PolyRaw.fst.comp (PolyRaw.fst.comp hm.raw)
  have v : PolyRaw (fun x : X => x.1.2) := .comp .fst .snd
  have e : PolyRaw (fun x : X => x.2) := .snd
  have g := raw_grid n' e v
  have hpass (c) : PolyRaw (fun x => passTriples (n x) (es x).length c) :=
    raw_rect hn hm (fun x i j => (grid (n x) j i c, grid (n x) j i c,
      base (n x) (es x).length j + i)) ((g c).pair ((g c).pair (natAdd (raw_base n' m' e) v)))
  have ha (c) : PolyRaw (fun x => absorbTriples (n x) (es x).length c) :=
    raw_rect hn hm (fun x i j => (grid (n x) j i c, grid (n x) ((j + 1) % (es x).length) i c,
      grid (n x) j i c)) ((g c).pair ((raw_grid n' (((e.comp .succ).pair m').comp natMod_raw)
        v c).pair (g c)))
  have hp := raw_port hn he
  exact ((((hf 0).append (hf 1) |>.append (hf 2)).append
    (((hpass 0).append (hpass 1)).append (hpass 2))).append
    (((ha 0).append (ha 1)).append (ha 2))).append (((hp 0).append (hp 1)).append (hp 2))

private theorem linksR : PolyRaw links := by
  have row : PolyRaw (fun x : List Row × Row × ℕ => x.2.1) := .comp .snd .fst
  have h := row.comp PolyRaw.snd
  have i : PolyRaw (fun x : List Row × Row × ℕ => x.2.2) := .comp .snd .snd
  refine (PolyRaw.listFlatMapIdx (f := fun _ u => if u.1.2 then [(u.2, u.2 + 1)] else [])
    PolyRaw.id (PolyRaw.ite h (i.pair (i.comp .succ)).singleton .nil)).congr ?_
  intro a
  unfold links
  induction a.zipIdx with
  | nil => rfl
  | cons x xs ih => cases hx : x.1.2 <;> simp [hx, ih]

private theorem finishR (ha : PolyRaw a) : PolyRaw (fun x => finish (a x)) :=
  natMul (.const 3) (ha.comp .succ)

private theorem barrierR (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw (fun x => barrier (a x) (b x)) := by
  have hs := (natMul (.const 2) (natAdd (natMul (.const 5) ha) (.const 4))).comp .succ
  exact natAdd (natMul hb hs) (natSub hs (.const 1))

private theorem blockR {D : α → ℕ} (ha : Small a) (hb : Small b) (hd : PolyRaw D) :
    PolyRaw (fun x => block (b x) (D x) (a x)) := by
  have hh : Small (fun x => half (b x) (a x)) := (ha.add hb).add (.const 1)
  have hz : PolyRaw (fun x : α × ℕ => half (b x.1) (a x.1)) := hh.lift.raw
  have hj : PolyRaw (fun x : α × ℕ => x.2) := .snd
  have hw := PolyRaw.ite (ltR hj hz) (.comp .fst hd) (.const 0)
  exact PolyRaw.listMap (f := fun x => line (D x) (half (b x) (a x))) ((Small.const 2).mul hh)
    ((hw.pair (ltR (hj.comp .succ) (natMul (.const 2) hz))).congr fun x => by simp [line])

private def clipped (p B : ℕ) (as : List ℕ) := as.map fun a => min a (p * B)

private theorem calendarR {p B : α → ℕ} {as : α → List ℕ} (hp : Small p) (hb : Small B)
    (ha : PolyRaw as) : PolyRaw (fun x => calendar (p x) (B x) (clipped (p x) (B x) (as x))) := by
  let xs := fun x => clipped (p x) (B x) (as x)
  let T := fun x => p x * span (B x)
  have ht : Small T := hp.mul (((Small.const 2).mul (((Small.const 5).mul hb).add (.const 4))).add
    (.const 1))
  have hd := natMul (.const 3) ht.raw
  have cap : Small (fun x : α × ℕ => p x.1 * B x.1) := (hp.mul hb).lift
  have hv := cap.lower (minR PolyRaw.snd cap.raw) (fun _ => min_le_right ..)
  have hx : PolyRaw xs := PolyRaw.listMap (f := fun x i => min i (p x * B x)) ha hv.raw
  have hblocks : PolyRaw (fun x => (xs x).flatMap (block (B x) (3 * T x))) := by
    have h := PolyRaw.listFlatMap (f := fun x i => block (B x) (3 * T x) (min i (p x * B x)))
      ha (blockR hv hb.lift (PolyRaw.fst.comp hd))
    exact h.congr fun _ => by simp [xs, clipped, List.flatMap_map]
  have hz : PolyRaw (fun x : α × ℕ => x.2) := .snd
  have hfill := PolyRaw.listMap (f := fun _ => fillRow) ht ((finishR hz).pair (.const false))
  have hbar := finishR (barrierR hb.lift.raw hz)
  have hend := PolyRaw.listMap (f := fun x => fillRow ∘ barrier (B x)) hp
    (hbar.pair (.const false))
  have hr : PolyRaw (fun x => rows (p x) (B x) (xs x)) :=
    hblocks.append (hfill.append (hfill.append hend))
  have hdates := PolyRaw.listMap (f := fun _ => Prod.fst) hr (PolyRaw.snd.comp .fst)
  have hw := (natAdd hz hb.lift.raw).comp .succ
  have hl := PolyRaw.listMap (f := fun x i => 3 * half (B x) i * half (B x) i) hx
    (natMul (natMul (.const 3) hw) hw)
  have hsum := (PolyRaw.listMap (f := fun _ => finish) ht (finishR hz)).comp sumR
  have hds := (PolyRaw.listMap (f := fun x => finish ∘ barrier (B x)) hp hbar).comp sumR
  have hcost := ((natSub (natAdd hsum (hl.comp sumR)) hds).pair (.const 2)).comp natDiv_raw
  exact hdates.pair ((hr.comp linksR).pair hcost)

end

open GraphColoring.Hardness GraphColoring.Transducer

-- Keep the unary coloring input alongside its transduced graph. Both clipping bounds
-- hold on the range of the reduction, not necessarily for arbitrary binary input data.
private abbrev Input := List Bool × GraphColoring.GraphColoringInstance

private def vertices (x : Input) := min x.2.1 (x.1.length + 3 * x.2.2.1.length)

private def build (x : Input) : F3UnitChainsLateJobsInstance :=
  let n := vertices x
  let es := x.2.2.1
  let p := bins n es.length
  let B := targetSize n es.length
  calendar p B (clipped p B (colorItems n es))

private theorem buildR : PolyRaw build := by
  have x : Small (fun x : Input => x.1.length) := PolyRaw.fst.comp .rangeLength
  have rest : PolyRaw (fun x : Input => x.2.2) := .comp .snd .snd
  have he := rest.comp PolyRaw.fst
  have m : Small (fun x : Input => x.2.2.1.length) := he.comp .rangeLength
  have cap := x.add ((Small.const 3).mul m)
  have n : Small vertices := cap.lower (minR (.comp .snd .fst) cap.raw) (fun _ => min_le_right ..)
  have q := (((Small.const 4).mul n).add (.const 1)).mul m
  have cut := ((Small.const 3).mul n).mul m
  have p := (((Small.const 9).mul n).add (.const 3)).mul m
  exact calendarR p (smallTarget q) (itemsR q cut.raw (triplesR n he))

private theorem reduceCol_valid (x : List Bool) :
    ∃ n es, reduceCol x = encodeE n es ∧ 1 ≤ es.length ∧
      ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
  unfold reduceCol
  split
  · rename_i φ _
    have hg := colGood_colSt φ
    refine ⟨(colSt φ).next, (colSt φ).em.reverse, rfl, ?_, fun e he =>
      hg.em_lt e (List.mem_reverse.mp he)⟩
    exact List.length_pos_of_mem (List.mem_reverse.mpr hg.palette.1)
  · exact ⟨4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], rfl, by decide, by decide⟩

private theorem correct (n : ℕ) (es : Edges) (hm : 1 ≤ es.length)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = o3UnitChainsNoWaitTotalTardinessDec
      (bitEncode (build (encodeE n es, target n es))) := by
  let k := n + 3 * es.length
  let gs := gad n es
  have hlen : es.length ≤ gs.length := by
    unfold gs
    clear he hm k
    induction es generalizing n with
    | nil => simp
    | cons e es ih =>
      specialize ih (n + 3)
      simp only [gad, gadget, List.length_append, List.length_cons, List.length_nil]
      omega
  have hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(he e h).1, (he e h).2.1⟩
  have hw := (wellFormed_target hb).2
  have hg : ∀ e ∈ gs, e.1 < k ∧ e.2 < k ∧ e.1 ≠ e.2 := fun e h =>
    ⟨(hw e h).1, (hw e h).2.1, (hw e h).2.2.1⟩
  have hv : vertices (encodeE n es, target n es) = k := by
    change min k ((encodeE n es).length + 3 * gs.length) = k
    apply min_eq_left
    simp only [k, encodeE_eq, List.length_append, List.length_cons, List.length_replicate]
    omega
  obtain ⟨ht, hiff⟩ := from_color k gs (by unfold k; omega) (hm.trans hlen) hg
  have clip : clipped (bins k gs.length) (targetSize k gs.length) (colorItems k gs) =
      colorItems k gs := by
    have h : ∀ a ∈ colorItems k gs, min a (bins k gs.length * targetSize k gs.length) = id a :=
      fun _ ha => min_eq_left ((List.le_sum_of_mem ha).trans_eq ht)
    exact (List.map_congr_left h).trans (List.map_id _)
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hb, ← colorable_target_iff he]
  simp only [build, hv, show (target n es).2.1 = gs from rfl, clip,
    o3UnitChainsNoWaitTotalTardinessDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact hiff

/-- **SAT reduces to NO-WAIT OPEN SHOP `O3|p_ij=1;chains;no-wait|ΣT_i`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust's classification (strongly NP-hard),
citing Timkovsky (2003); membership in NP is the certificate argument in
`O3UnitChainsNoWaitLateJobsWanted`. -/
public theorem satDec_polyManyOneRed_o3UnitChainsNoWaitTotalTardiness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec o3UnitChainsNoWaitTotalTardinessDec := by
  obtain ⟨F, hF, hf⟩ := buildR
  refine ⟨fun x => F (delimit (bitEncode (reduceCol x)) ++ convF (reduceCol x)),
    isPolyTime_reduceCol.comp ((FrameLoop.polyPack polyEncode isPolyTime_convF).comp hF),
    fun x => ?_⟩
  obtain ⟨n, es, hx, hm, he⟩ := reduceCol_valid x
  dsimp only
  rw [satDec_eq_col3Dec_reduceCol, hx, convF_encodeE, ← PolyRaw.encode_pair, hf]
  exact correct n es hm he

end MetaMathlibExt.Complexity.NPComplete.O3UnitChainsNoWaitTotalTardiness
