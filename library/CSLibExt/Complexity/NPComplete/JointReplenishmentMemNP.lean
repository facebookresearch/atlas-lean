/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.JointReplenishmentDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Algebra.BigOperators.Fin

/-!
# JOINT REPLENISHMENT (FINITE HORIZON) belongs to NP

The witness gives orders, stocks and running costs. It justifies each holding charge by
successively halving the stock, so that the verifier needs only addition and comparisons.
The verifier loops over supplied lists, not binary numbers. In particular, when there are no
items it does not need a table with one column per period.
-/

namespace MetaMathlibExt.Complexity.NPComplete.JointReplenishment

open BitstringEncoding Computability DecodedInputTests
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod length_bitEncode_list_le)

/-! ### The certificate and verifier -/

private abbrev Trace := List (ℕ × ℕ)

-- A line (q,p) asserts that p = h*q. Each nonzero line points to a smaller line which
-- justifies it by doubling and optionally adding h. No ordering of the lines is needed.
private def Product (h : ℕ) (l : Trace) : Prop :=
  ∀ z ∈ l, (z.1 = 0 ∧ z.2 = 0) ∨ ∃ y ∈ l, y.1 < z.1 ∧
    ((z.1 = y.1 + y.1 ∧ z.2 = y.2 + y.2) ∨
      (z.1 = y.1 + y.1 + 1 ∧ z.2 = y.2 + y.2 + h))

-- A cell stores the order, the cost so far within this period, the cost of all preceding
-- periods and a trace whose first line gives stock and its holding charge before ordering.
private abbrev Cell := ℕ × ℕ × ℕ × Trace
private abbrev Grid := List (List Cell)
private abbrev Certificate := ℕ × List ℕ × Grid

private def cell (g : Grid) (a t : ℕ) : Cell := ((g.getD a []).getD t (0, 0, 0, []))
private def order (g : Grid) (a t : ℕ) := (cell g a t).1
private def subtotal (g : Grid) (a t : ℕ) := (cell g a t).2.1
private def total (g : Grid) (t : ℕ) := (cell g 0 t).2.2.1
private def lines (g : Grid) (a t : ℕ) := (cell g a t).2.2.2
private def stock (g : Grid) (a t : ℕ) := ((lines g a t).getD 0 (0, 0)).1
private def charge (g : Grid) (a t : ℕ) := ((lines g a t).getD 0 (0, 0)).2

private def Covers (l : List ℕ) (n : ℕ) : Prop :=
  0 ∈ l ∧ ∀ j ∈ l, j < n → j + 1 ∈ l

-- Costs may be overestimated. In particular every positive order requires the same major
-- charge in the period total, so several such orders need only one payment.
private def Ledger (i : JointReplenishmentInstance) (n : ℕ) (l : List ℕ) (g : Grid) : Prop :=
  Covers l n ∧ Covers l i.1 ∧ total g i.1 ≤ i.2.2.2.2.2 ∧
  (∀ a ∈ l, a < n → stock g a 0 = 0) ∧
  ∀ t ∈ l, t < i.1 →
    total g t + subtotal g n t ≤ total g (t + 1) ∧
    ∀ a ∈ l, a < n →
      stock g a t + order g a t = demand i a t + stock g a (t + 1) ∧
      Product (holdingCost i a) (lines g a (t + 1)) ∧
      subtotal g a t + charge g a (t + 1) ≤ subtotal g (a + 1) t ∧
      (order g a t = 0 ∨
        (subtotal g a t + charge g a (t + 1) + minorCost i a ≤ subtotal g (a + 1) t ∧
         total g t + subtotal g n t + i.2.2.2.2.1 ≤ total g (t + 1)))

private def Valid (i : JointReplenishmentInstance) (c : Certificate) : Prop :=
  i.2.1.length = c.1 ∧ (∀ row ∈ i.2.1, row.length = i.1) ∧
  i.2.2.1.length = c.1 ∧ i.2.2.2.1.length = c.1 ∧
  (c.1 = 0 ∨ Ledger i c.1 c.2.1 c.2.2)

-- Compile the ledger one logical connective or field access at a time.
private theorem checks_valid : Checks (fun u : JointReplenishmentInstance × Certificate =>
    Valid u.1 u.2) := by
  unfold Valid Ledger Covers Product stock charge lines total subtotal order cell demand
    minorCost holdingCost
  repeat' first
    | apply Checks.and
    | apply Checks.or
    | apply Checks.all
    | apply Checks.any
    | apply Checks.imp
    | apply Checks.lengthEq
    | apply Checks.eq
    | apply Checks.mem
    | apply Checks.lt
    | apply Decoded.Reads.le
    | apply Reads.self
    | apply Reads.const
    | apply Decoded.Reads.getD
    | apply Decoded.Reads.add
    | apply Reads.fst
    | apply Reads.snd

/-! ### Relating running costs to the finite sums -/

open Finset

private abbrev Plan := ℕ → ℕ → ℕ

private def running (f : ℕ → ℕ) (n : ℕ) := ∑ j ∈ range n, f j

private theorem running_step (f : ℕ → ℕ) (n : ℕ) :
    running f (n + 1) = running f n + f n := sum_range_succ _ _

private theorem running_mono (f : ℕ → ℕ) {j k : ℕ} (h : j ≤ k) :
    running f j ≤ running f k := sum_le_sum_of_subset (range_mono h)

private theorem running_le (f : ℕ → ℕ) (n b : ℕ) (h : ∀ j < n, f j ≤ b) :
    running f n ≤ n * b := by
  simpa [running] using sum_le_card_nsmul (range n) f b (fun j hj => h j (mem_range.mp hj))

private theorem through {n : ℕ} (t : Fin n) (f : ℕ → ℕ) :
    (∑ j : Fin n with j ≤ t, f j) = running f (t + 1) := by
  rw [sum_filter]
  change (∑ j : Fin n, if j.val ≤ t.val then f j.val else 0) = _
  rw [Fin.sum_univ_eq_sum_range (fun j => if j ≤ t.val then f j else 0), ← sum_filter]
  have he : (range n).filter (· ≤ t.val) = range (t.val + 1) := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  rw [he]
  rfl

variable (i : JointReplenishmentInstance) (x : Plan)

private def inventory (a t : ℕ) := running (x a) t - running (demand i a) t

private def fee (t a : ℕ) := holdingCost i a * inventory i x a (t + 1) +
  if x a t ≠ 0 then minorCost i a else 0

private def major (t : ℕ) := if ∃ a : Fin (numItems i), x a t ≠ 0 then i.2.2.2.2.1 else 0

private def period (t : ℕ) := running (fee i x t) (numItems i) + major i x t

private theorem cost_eq :
    planCost i (fun a t => x a t) = running (period i x) i.1 := by
  unfold planCost ordered demanded
  simp only [through]
  rw [show running (period i x) i.1 = ∑ t : Fin i.1, period i x t from
    (Fin.sum_univ_eq_sum_range _ _).symm]
  unfold period
  simp_rw [show ∀ t, running (fee i x t) (numItems i) = ∑ a : Fin (numItems i), fee i x t a
    from fun _ => (Fin.sum_univ_eq_sum_range _ _).symm]
  rw [sum_add_distrib, sum_comm (f := fun (t : Fin i.1) (a : Fin (numItems i)) => fee i x t a)]
  simp only [fee, inventory, major, sum_add_distrib]
  ac_rfl

private def Meets : Prop :=
  ∀ a < numItems i, ∀ t ≤ i.1, running (demand i a) t ≤ running (x a) t

private theorem feasible_of_meets (hm : Meets i x) (hb : running (period i x) i.1 ≤ i.2.2.2.2.2) :
    JointReplenishmentFeasible i := by
  refine ⟨fun a t => x a t, fun a t => ?_, (cost_eq i x).trans_le hb⟩
  unfold demanded ordered
  rw [through, through t (x a)]
  exact hm a a.isLt _ t.isLt

/-! ### Soundness -/

private theorem product_sound {h : ℕ} {l : Trace} (hp : Product h l) :
    (l.getD 0 (0, 0)).2 = h * (l.getD 0 (0, 0)).1 := by
  suffices ∀ z ∈ l, z.2 = h * z.1 by
    cases l with
    | nil => simp
    | cons z zs => exact this z (by simp)
  intro z hz
  induction z using WellFounded.induction (measure (fun p : ℕ × ℕ => p.1)).wf with
  | h z ih =>
    rcases hp z hz with ⟨hq, he⟩ | ⟨y, hy, hlt, hstep⟩
    · simp [he, hq]
    have hh := ih y hlt hy
    rcases hstep with ⟨hq, he⟩ | ⟨hq, he⟩ <;> simp [hq, he, hh, Nat.mul_add]

private theorem Covers.mem {l : List ℕ} {n : ℕ} (h : Covers l n) {j : ℕ} (hj : j ≤ n) : j ∈ l := by
  induction j with
  | zero => exact h.1
  | succ j ih => exact h.2 _ (ih (by omega)) hj

private theorem accumulate (f c : ℕ → ℕ) (n : ℕ) (h : ∀ j < n, c j + f j ≤ c (j + 1)) :
    running f n ≤ c n := by
  induction n with
  | zero => simp [running]
  | succ n ih =>
    rw [running_step]
    exact (Nat.add_le_add_right (ih fun j hj => h j (by omega)) _).trans (h n (by omega))

private theorem ledger_sound {l : List ℕ} {g : Grid} (hl : Ledger i (numItems i) l g) :
    JointReplenishmentFeasible i := by
  obtain ⟨ha, ht, hb, hz, hs⟩ := hl
  have step (t : ℕ) (h : t < i.1) := hs t (ht.mem h.le) h
  have bal (a : ℕ) (h : a < numItems i) (t : ℕ) (h' : t ≤ i.1) :
      running (order g a) t = running (demand i a) t + stock g a t := by
    induction t with
    | zero => simp [running, hz a (ha.mem h.le) h]
    | succ t ih =>
      have he := ((step t h').2 a (ha.mem h.le) h).1
      rw [running_step, running_step, ih (by omega)]
      omega
  refine feasible_of_meets i (order g) (fun a h t h' => by rw [bal a h t h']; omega) ?_
  refine le_trans (accumulate _ (total g) _ ?_) hb
  intro t h
  have sub : running (fee i (order g) t) (numItems i) ≤ subtotal g (numItems i) t := by
    refine accumulate _ (fun a => subtotal g a t) _ ?_
    intro a he
    obtain ⟨-, hp, hlo, hhi⟩ := (step t h).2 a (ha.mem he.le) he
    have hc : charge g a (t + 1) = holdingCost i a * stock g a (t + 1) := product_sound hp
    have hi : inventory i (order g) a (t + 1) = stock g a (t + 1) := by
      unfold inventory
      rw [bal a he _ h, Nat.add_sub_cancel_left]
    unfold fee
    rw [hi, ← hc]
    split
    · rename_i hn
      rw [← Nat.add_assoc]
      exact (hhi.resolve_left hn).1
    · simpa using hlo
  unfold period major
  split
  · rename_i hex
    obtain ⟨a, he⟩ := hex
    have hh := (((step t h).2 a (ha.mem a.isLt.le) a.isLt).2.2.2.resolve_left he).2
    omega
  · have := (step t h).1
    omega

private theorem sound {c : Certificate} (hc : Valid i c) :
    WellFormed i ∧ JointReplenishmentFeasible i := by
  obtain ⟨hn, hw, hh, hk, hc⟩ := hc
  change numItems i = c.1 at hn
  rw [← hn] at hh hk hc
  refine ⟨⟨hw, hh, hk⟩, ?_⟩
  rcases hc with he | hl
  · apply feasible_of_meets i (fun _ _ => 0)
    · simp [Meets, he]
    · simp [period, running, major, he]
  · exact ledger_sound i hl

/-! ### Bounding the orders

Cap each order at the total demand for that item. A prefix containing a capped order already
covers even the full demand, and otherwise its sum is unchanged. Decreasing orders can only
reduce each of the three components of the cost. -/

private theorem cost_mono {y : Plan} (hy : ∀ a t, y a t ≤ x a t) :
    running (period i y) i.1 ≤ running (period i x) i.1 := by
  refine sum_le_sum fun t _ => Nat.add_le_add (sum_le_sum fun a _ => ?_) ?_
  · unfold fee inventory
    refine Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (sum_le_sum
      fun s _ => hy a s) _)) ?_
    have := hy a t
    split_ifs <;> omega
  · unfold major
    split
    · rename_i h
      obtain ⟨a, ha⟩ := h
      have he : ∃ b : Fin (numItems i), x b t ≠ 0 := ⟨a, by have := hy a t; omega⟩
      simp [he]
    · exact Nat.zero_le _

private theorem capped (hf : JointReplenishmentFeasible i) :
    ∃ y : Plan, Meets i y ∧ running (period i y) i.1 ≤ i.2.2.2.2.2 ∧
      ∀ a t, y a t ≤ running (demand i a) i.1 := by
  obtain ⟨z, hz, hb⟩ := hf
  let u : Plan := fun a t => if ha : a < numItems i then
    if ht : t < i.1 then z ⟨a, ha⟩ ⟨t, ht⟩ else 0 else 0
  have hu : (fun (a : Fin (numItems i)) (t : Fin i.1) => u a t) = z := by
    funext a t
    simp [u, a.isLt, t.isLt]
  let y : Plan := fun a t => min (u a t) (running (demand i a) i.1)
  refine ⟨y, ?_, (cost_mono i u (y := y) (fun _ _ => min_le_left _ _)).trans ?_,
    fun _ _ => min_le_right _ _⟩
  · intro a ha t ht
    by_cases h : ∃ j < t, running (demand i a) i.1 ≤ u a j
    · obtain ⟨j, hj, h⟩ := h
      have he : y a j = running (demand i a) i.1 := min_eq_right h
      exact (running_mono _ ht).trans (he ▸ (single_le_sum (f := y a)
        (fun _ _ => Nat.zero_le _) (mem_range.mpr hj)))
    · have he : running (y a) t = running (u a) t := by
        refine sum_congr rfl fun j hj => min_eq_left ?_
        exact le_of_not_ge fun e => h ⟨j, mem_range.mp hj, e⟩
      rw [he]
      cases t with
      | zero => simp [running]
      | succ t =>
        rw [← hu] at hz
        have hh := hz ⟨a, ha⟩ ⟨t, ht⟩
        unfold demanded ordered at hh
        rw [through, through _ (u a)] at hh
        exact hh
  · rw [← cost_eq, hu]
    exact hb

/-! ### Building the grid -/

private def tabulate {A : Type} (n : ℕ) (f : ℕ → A) := (List.range (n + 1)).map f

private theorem entry {A : Type} {n j : ℕ} (f : ℕ → A) (d : A) (h : j ≤ n) :
    (tabulate n f).getD j d = f j := by
  rw [List.getD_eq_getElem _ _ (by simp [tabulate]; omega)]
  simp [tabulate]

private def halve (h q : ℕ) : Trace :=
  tabulate q.size fun j => (q / 2 ^ j, h * (q / 2 ^ j))

private theorem halve_head (h q : ℕ) : (halve h q).getD 0 (0, 0) = (q, h * q) := by
  unfold halve
  rw [entry _ _ (Nat.zero_le _)]
  simp

private theorem halve_product (h q : ℕ) : Product h (halve h q) := by
  intro z hz
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
  rw [List.mem_range] at hj
  by_cases he : q / 2 ^ j = 0
  · left
    simp [he]
  have hj' : j < q.size := by
    by_contra hn
    exact he (Nat.div_eq_of_lt (Nat.size_le.mp (le_of_not_gt hn)))
  refine Or.inr ⟨_, List.mem_map.mpr ⟨j + 1, List.mem_range.mpr (by omega), rfl⟩, ?_⟩
  simp only [pow_succ, ← Nat.div_div_eq_div_mul]
  refine ⟨Nat.div_lt_self (Nat.pos_of_ne_zero he) (by decide), ?_⟩
  generalize q / 2 ^ j = b
  rcases (show b = b / 2 + b / 2 ∨ b = b / 2 + b / 2 + 1 by omega) with e | e
  · exact Or.inl ⟨e, (congrArg (h * ·) e).trans (Nat.mul_add _ _ _)⟩
  · exact Or.inr ⟨e, (congrArg (h * ·) e).trans (by rw [Nat.mul_add, Nat.mul_add, Nat.mul_one])⟩

private def makeCell (a t : ℕ) : Cell :=
  (x a t, if t < i.1 then running (fee i x t) a else 0, running (period i x) t,
    halve (holdingCost i a) (inventory i x a t))

private def grid : Grid := tabulate (numItems i) fun a => tabulate i.1 (makeCell i x a)

private theorem cell_grid {a t : ℕ} (ha : a ≤ numItems i) (ht : t ≤ i.1) :
    cell (grid i x) a t = makeCell i x a t := by
  unfold cell grid
  rw [entry _ _ ha, entry _ _ ht]

private theorem grid_valid (hw : WellFormed i) (hm : Meets i x)
    (hb : running (period i x) i.1 ≤ i.2.2.2.2.2) {n : ℕ} (ha : numItems i ≤ n) (ht : i.1 ≤ n) :
    Valid i (numItems i, List.range (n + 1), grid i x) := by
  have cover (m : ℕ) (h : m ≤ n) : Covers (List.range (n + 1)) m := by
    simp only [Covers, List.mem_range]
    exact ⟨by omega, fun _ _ _ => by omega⟩
  refine ⟨rfl, hw.1, hw.2.1, hw.2.2, Or.inr ⟨cover _ ha, cover _ ht, ?_, ?_, ?_⟩⟩
  · unfold total
    rw [cell_grid _ _ (Nat.zero_le _) le_rfl]
    exact hb
  · intro a _ h
    simp only [stock, lines, cell_grid i x h.le (Nat.zero_le _), makeCell, halve_head]
    simp [inventory, running]
  · intro t _ h
    have he : total (grid i x) t = running (period i x) t := by
      unfold total
      rw [cell_grid _ _ (Nat.zero_le _) h.le]
      rfl
    have he' : total (grid i x) (t + 1) = running (period i x) t +
        (running (fee i x t) (numItems i) + major i x t) := by
      unfold total
      rw [cell_grid _ _ (Nat.zero_le _) h]
      exact running_step (period i x) t
    have sub (a : ℕ) (e : a ≤ numItems i) :
        subtotal (grid i x) a t = running (fee i x t) a := by
      simp [subtotal, cell_grid i x e h.le, makeCell, h]
    rw [he, he', sub _ le_rfl]
    refine ⟨by omega, ?_⟩
    intro a _ e
    rw [sub a e.le, sub (a + 1) e, running_step]
    simp only [order, stock, charge, lines, cell_grid i x e.le h.le, cell_grid i x e.le h,
      makeCell, halve_head]
    refine ⟨?_, halve_product _ _, ?_, ?_⟩
    · have h₁ := hm a e t h.le
      have h₂ := hm a e (t + 1) h
      unfold inventory
      rw [running_step, running_step] at h₂ ⊢
      omega
    · exact Nat.add_le_add_left (Nat.le_add_right _ _) _
    · by_cases hx : x a t = 0
      · exact Or.inl hx
      · have ho : ∃ b : Fin (numItems i), x b t ≠ 0 := ⟨⟨a, e⟩, hx⟩
        right
        simp [fee, hx, major, ho, Nat.add_assoc]

/-! ### Bounds in terms of the raw input length

Each field below has a representation within the input budget. For a binary natural that
costs at most one extra bit upon normalisation. -/

section

variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B] {n : ℕ}

private def Fits (n : ℕ) (a : A) : Prop := ∃ p : List Bool, p.length ≤ n ∧ bitDecode p = some a

private theorem Fits.left {p : A × B} (h : Fits n p) : Fits n p.1 := by
  obtain ⟨s, hs, he⟩ := h
  exact ⟨_, by have := length_frames s; omega, (decode_pair_fields he).1⟩

private theorem Fits.right {p : A × B} (h : Fits n p) : Fits n p.2 := by
  obtain ⟨s, hs, he⟩ := h
  exact ⟨_, (length_afterFrame_le s).trans hs, (decode_pair_fields he).2⟩

private theorem Fits.length {l : List A} (h : Fits n l) : l.length ≤ n := by
  obtain ⟨_, hs, he⟩ := h
  exact (decoded_list_length_le he).trans hs

private theorem Fits.get {l : List A} (h : Fits n l) (j : ℕ) (d : A)
    (hd : bitDecode [] = some d) : Fits n (l.getD j d) := by
  obtain ⟨s, hs, he⟩ := h
  by_cases hj : j < l.length
  · obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp he
    have rel := List.mapM_eq_some_iff_forall₂.mp hm
    have hj' : j < bs.length := rel.length_eq.symm ▸ hj
    rw [List.getD_eq_getElem _ _ hj]
    refine ⟨bs[j], ?_, rel.get hj' hj⟩
    rw [blocks_decode_sound hb, List.length_flatten] at hs
    have hmem : (delimit bs[j]).length ∈ (bs.map delimit).map List.length :=
      List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, List.getElem_mem hj', rfl⟩, rfl⟩
    have hh := (List.le_sum_of_mem hmem).trans hs
    rw [length_delimit] at hh
    omega
  · rw [List.getD_eq_default _ _ (le_of_not_gt hj)]
    exact ⟨[], Nat.zero_le _, hd⟩

private theorem Fits.bits {a : ℕ} (h : Fits n a) : a.size ≤ n + 1 := by
  obtain ⟨s, hs, he⟩ := h
  have e : decodeNat s = a := Option.some.inj he
  have hn := Cslib.Complexity.FramedCNF.length_normalizeNat_le s
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, e,
    BinaryNatEncoding.length_encodeNat] at hn
  omega

-- A table indexed from zero through n has n+1 framed entries.
private theorem tabulate_bound {f : ℕ → A} {m b : ℕ} (hm : m ≤ n)
    (h : ∀ j ≤ m, (bitEncode (f j)).length ≤ b) :
    (bitEncode (tabulate m f)).length ≤ (n + 1) * (2 * b + 1) := by
  refine (length_bitEncode_list_le (m := b) ?_).trans (Nat.mul_le_mul_right _ ?_)
  · intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
    exact h j (Nat.le_of_lt_succ (List.mem_range.mp hj))
  · simpa [tabulate] using hm

end

-- The product has at most the sum of the bit budgets of its factors.
private theorem product_bits {a b j k : ℕ} (ha : a.size ≤ j) (hb : b.size ≤ k) :
    (a * b).size ≤ j + k := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.size_le.mp ha) (Nat.size_le.mp hb)

private theorem halve_bound {h q n : ℕ} (hh : h.size ≤ n) (hq : q.size ≤ 3 * n) :
    (bitEncode (halve h q)).length ≤ (3 * n + 1) * (2 * (10 * n + 1) + 1) := by
  refine tabulate_bound hq fun j _ => ?_
  have hj := (Nat.size_le_size (Nat.div_le_self q (2 ^ j))).trans hq
  have hp := product_bits hh hj
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  omega

-- The two indices and all the original numbers are small. The cap bounds the bit length
-- of orders by twice the budget and of stock by three times the budget.
private theorem cell_bound {n : ℕ} (hi : Fits n i) (ht : i.1 ≤ n)
    (hb : running (period i x) i.1 ≤ i.2.2.2.2.2)
    (hx : ∀ a t, x a t ≤ running (demand i a) i.1) {a t : ℕ} (ha : a ≤ numItems i) (he : t ≤ i.1) :
    (bitEncode (makeCell i x a t)).length ≤
      8 * (n + 1) + 3 + (3 * (n + 1) + 1) * (2 * (10 * (n + 1) + 1) + 1) := by
  have hd (j : ℕ) : (demand i a j).size ≤ n + 1 :=
    ((hi.right.left.get a [] rfl).get j 0 rfl).bits
  have hs (m : ℕ) (h : m ≤ n) : m.size ≤ n + 1 :=
    Nat.size_le.mpr (lt_trans (by omega : m < n + 1) Nat.lt_two_pow_self)
  have hsx (u : ℕ) : (x a u).size ≤ 2 * (n + 1) := by
    have e : running (demand i a) i.1 ≤ i.1 * (2 ^ (n + 1) - 1) :=
      running_le _ _ _ (fun j _ => Nat.le_sub_one_of_lt (Nat.size_le.mp (hd j)))
    have hp := product_bits (hs i.1 ht) (Nat.size_le.mpr (Nat.sub_lt
      (by positivity : 0 < 2 ^ (n + 1)) (by decide : 0 < 1)))
    exact (Nat.size_le_size ((hx a u).trans e)).trans (by omega)
  have hq : (inventory i x a t).size ≤ 3 * (n + 1) := by
    have e : running (x a) t ≤ t * (2 ^ (2 * (n + 1)) - 1) :=
      running_le _ _ _ (fun j _ => Nat.le_sub_one_of_lt (Nat.size_le.mp (hsx j)))
    have hp := product_bits (hs t (he.trans ht)) (Nat.size_le.mpr (Nat.sub_lt
      (by positivity : 0 < 2 ^ (2 * (n + 1))) (by decide : 0 < 1)))
    exact (Nat.size_le_size ((Nat.sub_le _ _).trans e)).trans (by omega)
  have hh : (holdingCost i a).size ≤ n + 1 := (hi.right.right.left.get a 0 rfl).bits
  have hc := halve_bound hh hq
  have hB := hi.right.right.right.right.right.bits
  have ht' := (Nat.size_le_size ((running_mono (period i x) he).trans hb)).trans hB
  have hsub : (if t < i.1 then running (fee i x t) a else 0).size ≤ n + 1 := by
    split
    · rename_i h
      have he' := (running_mono (period i x) (show t + 1 ≤ i.1 from h)).trans hb
      rw [running_step, period] at he'
      have := running_mono (fee i x t) ha
      exact (Nat.size_le_size (by omega : running (fee i x t) a ≤ i.2.2.2.2.2)).trans hB
    · simp
  simp only [makeCell, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  have := hsx t
  omega

-- Each layer of the grid adds one delimiter per element and doubles the payload length.
-- The same expression gives the arithmetic bound and the polynomial in the NP witness.
private def gridBudget {R : Type} [CommSemiring R] (n : R) : R :=
  let m := n + 1
  let cellBits := 8 * m + 3 + (3 * m + 1) * (2 * (10 * m + 1) + 1)
  let rowBits := m * (2 * cellBits + 1)
  m * (2 * rowBits + 1)

private def budget {R : Type} [CommSemiring R] (n : R) : R :=
  let m := n + 1
  2 * m + 1 + (2 * (m * (2 * m + 1)) + 1 + gridBudget n)

private theorem complete {n : ℕ} (hi : Fits n i) (hw : WellFormed i)
    (hf : JointReplenishmentFeasible i) :
    ∃ c, Valid i c ∧ (bitEncode c).length ≤ budget n := by
  have ha : numItems i ≤ n := hi.right.left.length
  have hg : ∃ g : Grid, Valid i (numItems i, List.range (n + 1), g) ∧
      (bitEncode g).length ≤ gridBudget n := by
    unfold gridBudget
    by_cases hz : numItems i = 0
    · exact ⟨[], ⟨rfl, hw.1, hw.2.1, hw.2.2, Or.inl hz⟩, Nat.zero_le _⟩
    have ht : i.1 ≤ n := by
      have h0 : 0 < i.2.1.length := Nat.pos_of_ne_zero hz
      have hr := (hi.right.left.get 0 [] rfl).length
      rw [List.getD_eq_getElem _ _ h0, hw.1 _ (List.getElem_mem h0)] at hr
      exact hr
    obtain ⟨y, hm, hb, hx⟩ := capped i hf
    refine ⟨grid i y, grid_valid i y hw hm hb ha ht, tabulate_bound ha fun a e =>
      tabulate_bound ht fun t h => cell_bound i y hi ht hb hx e h⟩
  obtain ⟨g, hv, h⟩ := hg
  refine ⟨_, hv, ?_⟩
  have hl := bounded_nat_list_encode_length_le (List.range (n + 1)) (n + 1)
    (by simp) (fun _ => List.mem_range.mp)
  have hn : (numItems i).size ≤ n + 1 :=
    Nat.size_le.mpr (lt_trans (by omega : numItems i < n + 1) Nat.lt_two_pow_self)
  rw [length_bitEncode_prod, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  simp only [budget]
  omega

/-- **JOINT REPLENISHMENT (FINITE HORIZON) belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem jointReplenishment_mem_NP :
    jointReplenishmentDec ∈ Cslib.Complexity.NP := by
  have hi : PolyDecodable JointReplenishmentInstance := by
    repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  have hc : PolyDecodable Certificate := by
    repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ JointReplenishmentFeasible i)
    (check := Valid) hi hc (budget Polynomial.X) (fun s => ?_) checks_valid
    (fun i _ h => sound i h) (fun s i hs h => ?_)
  · cases hs : bitDecode (α := JointReplenishmentInstance) s <;> simp [jointReplenishmentDec, hs]
  · obtain ⟨c, hv, hl⟩ := complete i (n := s.length) ⟨s, le_rfl, hs⟩ h.1 h.2
    exact ⟨c, hv, by simpa [budget, gridBudget] using hl⟩

end MetaMathlibExt.Complexity.NPComplete.JointReplenishment
