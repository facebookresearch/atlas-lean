/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IntegralFlowHomologousArcsDefs
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListChecks
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Forall2
import Mathlib.Tactic.Linarith

/-!
# INTEGRAL FLOW WITH HOMOLOGOUS ARCS belongs to NP

`integralFlowHomologousArcs_mem_NP` uses one flow record per arc and certificates of the
incoming and outgoing sums at each incident vertex and the sink.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IntegralFlowHomologousArcs

section Helpers

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod)
open MaximumWeightConnectedSubgraph (frames_of_decode size_decodeNat_le)
open GraphColoring.Verification.Top (decode_delimit_append)

private abbrev Bits := List Bool

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

private def Aligned (p : B → C → Prop) (l : List B) (m : List C) :=
  l.length = m.length ∧ ∀ z ∈ l.zip m, p z.1 z.2

private theorem testAligned {f : A → List B} {g : A → List C} (hf : Reads f) (hg : Reads g)
    (p : A → B → C → Prop) (hp : Tests fun z : A × B × C => p z.1 z.2.1 z.2.2) :
    Tests fun a => Aligned (p a) (f a) (g a) := by
  have h : Tests fun a => List.Forall₂ (p a) (f a) (g a) :=
    BusRouting.Reads.zip (p := p) hf hg hp
  simpa only [Aligned, List.forall₂_iff_zip, Prod.forall] using h

-- A failed check leaves the input unchanged. Otherwise one frame is consumed.
private def scanStep (r : Bits → Bool) (x : Bits) :=
  if r x then afterFrame x else x

private def Tails (p : A → List A → Prop) : List A → Prop
  | [] => True
  | a :: l => p a l ∧ Tails p l

private theorem scan_correct {p : A → List A → Prop} {r : Bits → Bool}
    (hr : ∀ x (z : A × List A), bitDecode x = some z → (r x = true ↔ p z.1 z.2))
    {x : Bits} {l : List A} (hx : bitDecode x = some l) (n : ℕ) (hn : l.length ≤ n) :
    (scanStep r)^[n] x = [] ↔ Tails p l := by
  induction l generalizing x n with
  | nil =>
    rw [ListChecks.eq_nil_of_bitDecode_eq_nil hx,
      Function.iterate_fixed (show scanStep r [] = [] by simp [scanStep])]
    simp [Tails]
  | cons a l ih =>
    have hne : x ≠ [] := by rintro rfl; cases hx
    have hpair : bitDecode x = some (a, l) := by
      obtain ⟨_, rfl, h⟩ := frames_of_decode hx
      cases h with
      | cons ha _ =>
        simp [decode_list_delimit, ha, Option.map_eq_some_iff] at hx
        simp [decode_delimit_append, ha, hx]
    have hl := (decode_pair_fields hpair).2
    have hp := hr x (a, l) hpair
    rw [Tails, ← hp]
    by_cases h : r x = true
    · cases n with
      | zero => simp at hn
      | succ n =>
        rw [Function.iterate_succ_apply, show scanStep r x = afterFrame x by simp [scanStep, h],
          ih hl n (by simpa using hn)]
        simp [h]
    · rw [Function.iterate_fixed (show scanStep r x = x by simp [scanStep, h])]
      simp [hne, h]

private theorem testTails {f : A → List B} (hf : Reads f) (p : B → List B → Prop)
    (hp : Tests fun z : B × List B => p z.1 z.2) : Tests fun a => Tails p (f a) := by
  obtain ⟨_, h, e⟩ := hf
  obtain ⟨r, k, d⟩ := hp
  have hs : IsPolyTime (scanStep r) :=
    polyIte k polyAfterFrame (show IsPolyTime (id : Bits → Bits) from
      ⟨Turing.idComputableInPolyTime bitEncode⟩)
  have hi := hs.iterate 0 fun x => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_afterFrame_le x
    unfold scanStep
    split <;> omega
  refine ⟨_, (h.comp hi).comp polyIsEmpty, fun x a ha => ?_⟩
  simp only [Function.comp_apply, List.isEmpty_iff]
  apply scan_correct (p := p) d (e x a ha)
  rw [length_bitEncode_bits]
  have := decoded_list_length_le (e x a ha)
  omega

private abbrev Inst := IntegralFlowHomologousArcsInstance
private abbrev Row := ℕ × ℕ × ℕ
private abbrev Trace := List (ℕ × ℕ)
private abbrev Account := ℕ × Trace × Trace
private abbrev Cert := List Row × List Account × ℕ

private def edge (a : Row) := (a.1, a.2.1)
private def total (l : Trace) := (l.headD (0, 0)).2
private def recurrence (z : ℕ × ℕ) (l : Trace) := z.1 + total l = z.2

private def Counts (rows : List Row) (v : ℕ) (side : Row → ℕ) (l : Trace) :=
  Tails recurrence l ∧ Aligned (fun a z => z.1 = if side a = v then a.2.2 else 0) rows l

private def Balanced (rows : List Row) (s t R k : ℕ) (b : Account) :=
  Counts rows b.1 (fun a => a.2.1) b.2.1 ∧ Counts rows b.1 Prod.fst b.2.2 ∧
  (b.1 ≠ s → b.1 ≠ t → total b.2.1 = total b.2.2) ∧
  (b.1 = t → R + total b.2.2 = k ∧ k ≤ total b.2.1)

private def Valid (i : Inst) (w : Cert) :=
  i.2.2.1 < i.1 ∧ i.2.2.2.1 < i.1 ∧ 0 < i.2.2.2.2.1 ∧
  Tails (fun a l => ∀ b ∈ l, edge a ≠ edge b) i.2.1 ∧
  (∀ a ∈ i.2.1, a.1 < i.1 ∧ a.2.1 < i.1 ∧ a.1 ≠ a.2.1 ∧ 0 < a.2.2) ∧
  Aligned (fun a b => edge a = edge b ∧ b.2.2 ≤ a.2.2) i.2.1 w.1 ∧
  (∀ h ∈ i.2.2.2.2.2, ∃ a ∈ w.1, ∃ b ∈ w.1,
    edge a = h.1 ∧ edge b = h.2 ∧ a.2.2 = b.2.2) ∧
  (∀ b ∈ w.2.1, Balanced w.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 w.2.2 b) ∧
  (∃ b ∈ w.2.1, b.1 = i.2.2.2.1) ∧
  ∀ a ∈ w.1, (∃ b ∈ w.2.1, b.1 = a.1) ∧ ∃ b ∈ w.2.1, b.1 = a.2.1

private theorem testSame {f g : A → ℕ × ℕ} (hf : Reads f) (hg : Reads g) :
    Tests fun a => f a = g a := by
  simpa only [Prod.ext_iff] using (hf.left.eq hg.left).both (hf.right.eq hg.right)

private theorem readEdge {f : A → Row} (hf : Reads f) : Reads fun a => edge (f a) :=
  DecodedInputTests.Reads.pair (f := fun a => (f a).1) (g := fun a => (f a).2.1)
    hf.left hf.right.left

private theorem readTotal {f : A → Trace} (hf : Reads f) : Reads fun a => total (f a) := by
  simpa only [total, List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getD_eq_getElem?_getD]
    using (hf.getD (fixed 0) (0, 0)).right

private theorem testCounts {f : A → List Row} {v : A → ℕ} {l : A → Trace}
    (hf : Reads f) (hv : Reads v) (hl : Reads l) (side : Row → ℕ)
    (hs : ∀ g : A × Row × ℕ × ℕ → Row, Reads g → Reads fun z => side (g z)) :
    Tests fun a => Counts (f a) (v a) side (l a) := by
  have z := source (α := (ℕ × ℕ) × Trace)
  refine (testTails hl recurrence ((z.left.left.add (readTotal z.right)).eq z.left.right)).both ?_
  apply testAligned hf hl (fun a r u => u.1 = if side r = v a then r.2.2 else 0)
  have y := source (α := A × Row × ℕ × ℕ)
  have c := (hs _ y.right.left).eq hv.up
  have b := y.right.right.left
  have aux (u x y r : ℕ) : (u = if x = y then r else 0) ↔
      ((x = y → u = r) ∧ (x ≠ y → u = 0)) := by by_cases h : x = y <;> simp [h]
  simpa only [aux] using
    (c.imp (b.eq y.right.left.right.right)).both (c.neg.imp (b.eq (fixed 0)))

private theorem testBalanced :
    Tests fun z : (Inst × Cert) × Account =>
      Balanced z.1.2.1 z.1.1.2.2.1 z.1.1.2.2.2.1 z.1.1.2.2.2.2.1 z.1.2.2.2 z.2 := by
  have y := source (α := (Inst × Cert) × Account)
  have rows := y.left.right.left
  have b := y.right
  have u := readTotal b.right.left
  have v := readTotal b.right.right
  have k := y.left.right.right.right
  have i := y.left.left.right.right
  have t := b.left.eq i.right.left
  exact (testCounts rows b.left b.right.left (fun a => a.2.1) (fun _ h => h.right.left)).both
    ((testCounts rows b.left b.right.right Prod.fst (fun _ h => h.left)).both
      (((b.left.eq i.left).neg.imp (t.neg.imp (u.eq v))).both
        (t.imp (((i.right.right.left.add v).eq k).both (k.le u)))))

private theorem testValid : Tests fun z : Inst × Cert => Valid z.1 z.2 := by
  have y := source (α := Inst × Cert)
  have i := y.left
  have d := i.right.right
  have w := y.right
  unfold Valid
  apply Tests.both (d.left.lt i.left)
  apply Tests.both (d.right.left.lt i.left)
  apply Tests.both ((fixed 0).lt d.right.right.left)
  refine Tests.both (testTails i.right.left _ ?_) ?_
  · have x := source (α := Row × List Row)
    have q := source (α := (Row × List Row) × Row)
    exact x.right.all (testSame (readEdge q.left.left) (readEdge q.right)).neg
  refine Tests.both (i.right.left.all ?_) ?_
  · have b := (source (α := (Inst × Cert) × Row)).right
    exact (b.left.lt i.left.up).both ((b.right.left.lt i.left.up).both
      ((b.left.eq b.right.left).neg.both ((fixed 0).lt b.right.right)))
  refine Tests.both (testAligned i.right.left w.left _ ?_) ?_
  · have j := (source (α := (Inst × Cert) × Row × Row)).right
    exact (testSame (readEdge j.left) (readEdge j.right)).both
      (j.right.right.right.le j.left.right.right)
  refine Tests.both (d.right.right.right.all ?_) ?_
  · have h := (source (α := (Inst × Cert) × ((ℕ × ℕ) × ℕ × ℕ))).right
    have p := source (α := (((Inst × Cert) × ((ℕ × ℕ) × ℕ × ℕ)) × Row) × Row)
    exact w.left.up.ex (w.left.up.up.ex
      ((testSame (readEdge p.left.right) h.left.up.up).both
        ((testSame (readEdge p.right) h.right.up.up).both
          (p.left.right.right.right.eq p.right.right.right))))
  apply Tests.both (w.right.left.all testBalanced)
  have g := (source (α := (Inst × Cert) × Account)).right
  apply Tests.both (w.right.left.ex (g.left.eq d.right.left.up))
  have l := source (α := ((Inst × Cert) × Row) × Account)
  exact w.left.all ((w.right.left.up.ex (l.right.left.eq l.left.right.left)).both
    (w.right.left.up.ex (l.right.left.eq l.left.right.right.left)))

private def amount (side : Row → ℕ) (v : ℕ) (a : Row) :=
  if side a = v then a.2.2 else 0

private def volume (side : Row → ℕ) (v : ℕ) (l : List Row) :=
  (l.map (amount side v)).sum

private def src (a : Row) := a.1
private def dst (a : Row) := a.2.1

private def value (l : List Row) (u v : ℕ) :=
  (l.map fun a => if edge a = (u, v) then a.2.2 else 0).sum

omit [BitstringEncoding B] [BitstringEncoding C] in
private theorem align_cons {p : B → C → Prop} {a : B} {b : C} {l : List B} {m : List C} :
    Aligned p (a :: l) (b :: m) ↔ p a b ∧ Aligned p l m := by
  simp [Aligned, and_left_comm]

private theorem counts_total {rows : List Row} {v : ℕ} {side : Row → ℕ} {l : Trace}
    (h : Counts rows v side l) : total l = volume side v rows := by
  induction rows generalizing l with
  | nil =>
    have hl : l = [] := List.length_eq_zero_iff.mp h.2.1.symm
    subst hl
    rfl
  | cons a rows ih =>
    cases l with
    | nil => simp [Counts, Aligned] at h
    | cons z l =>
      obtain ⟨⟨hz, hl⟩, he, hm⟩ := (show (recurrence z l ∧ Tails recurrence l) ∧ _ from
        ⟨h.1, align_cons.mp h.2⟩)
      change z.2 = amount side v a + volume side v rows
      rw [← show z.1 + total l = z.2 from hz, ih ⟨hl, hm⟩, he]
      rfl

private def traceOf (side : Row → ℕ) (v : ℕ) : List Row → Trace
  | [] => []
  | a :: l => (amount side v a, volume side v (a :: l)) :: traceOf side v l

private theorem counts_trace (side : Row → ℕ) (v : ℕ) (l : List Row) :
    Counts l v side (traceOf side v l) := by
  induction l with
  | nil => exact ⟨trivial, rfl, by simp⟩
  | cons a l ih =>
    rw [traceOf]
    refine ⟨⟨?_, ih.1⟩, align_cons.mpr ⟨rfl, ih.2⟩⟩
    change amount side v a + total (traceOf side v l) = volume side v (a :: l)
    rw [counts_total ih]
    rfl

private theorem distinct_iff (l : List Row) :
    Tails (fun a l => ∀ b ∈ l, edge a ≠ edge b) l ↔ (l.map edge).Nodup := by
  induction l with
  | nil => simp [Tails]
  | cons a l ih => rw [Tails, ih]; simp [eq_comm]

private theorem value_absent (l : List Row) (u v : ℕ) (h : (u, v) ∉ l.map edge) :
    value l u v = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    change (if edge a = (u, v) then a.2.2 else 0) + value l u v = 0
    simp [Ne.symm h.1, ih h.2]

private theorem value_mem {l : List Row} (hd : (l.map edge).Nodup) {a : Row} (ha : a ∈ l) :
    value l a.1 a.2.1 = a.2.2 := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    simp only [List.map_cons, List.nodup_cons] at hd
    change (if edge b = edge a then b.2.2 else 0) + value l a.1 a.2.1 = _
    rcases List.mem_cons.mp ha with rfl | ha
    · simp [value_absent l _ _ hd.1]
    · have hne : edge b ≠ edge a := fun he => hd.1 (he.symm ▸ List.mem_map_of_mem ha)
      simp [hne, ih hd.2 ha]

private theorem capacity_value (i : Inst) (h : (arcs i).Nodup) (u v : ℕ) :
    capacity i u v = value i.2.1 u v := by
  unfold capacity
  change (i.2.1.map edge).Nodup at h
  generalize i.2.1 = l at *
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    change _ = (if edge a = (u, v) then a.2.2 else 0) + value l u v
    by_cases he : edge a = (u, v)
    · have hz := value_absent l u v (he ▸ h.1)
      simp only [he, ↓reduceIte, hz, Nat.add_zero]
      simp [List.find?, (Prod.mk.inj he).1, (Prod.mk.inj he).2]
    · simp only [he, ↓reduceIte, Nat.zero_add, ← ih h.2]
      simp [List.find?, show ¬(a.1 = u ∧ a.2.1 = v) from fun hh => he (Prod.ext hh.1 hh.2)]

private theorem aligned_values {l m : List Row}
    (h : Aligned (fun a b => edge a = edge b ∧ b.2.2 ≤ a.2.2) l m) :
    l.map edge = m.map edge ∧ ∀ u v, value m u v ≤ value l u v := by
  induction l generalizing m with
  | nil =>
    have := h.1
    simp at this
    have : m = [] := List.length_eq_zero_iff.mp this.symm
    subst m
    exact ⟨rfl, fun _ _ => le_rfl⟩
  | cons a l ih =>
    cases m with
    | nil => simp [Aligned] at h
    | cons b m =>
      obtain ⟨⟨he, hb⟩, hm⟩ := align_cons.mp h
      obtain ⟨he', hi⟩ := ih hm
      refine ⟨by simp [he, he'], fun u v => ?_⟩
      unfold value
      simp only [List.map_cons, List.sum_cons, he]
      exact Nat.add_le_add (by split <;> first | exact hb | exact le_rfl) (hi u v)

private theorem sums {n : ℕ} {l : List Row}
    (hr : ∀ e ∈ l.map edge, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (v : Fin n) :
    (∑ u : Fin n, value l u v) = volume dst v l ∧
    (∑ u : Fin n, value l v u) = volume src v l := by
  induction l with
  | nil => simp [value, volume]
  | cons a l ih =>
    simp only [List.map_cons, List.mem_cons, forall_eq_or_imp] at hr
    obtain ⟨hi, ho⟩ := ih hr.2
    have h₁ (u : Fin n) : edge a = (u.val, v.val) ↔
        u = (⟨a.1, hr.1.1⟩ : Fin n) ∧ dst a = v.val := by
      simp [edge, dst, Fin.ext_iff, eq_comm]
    have h₂ (u : Fin n) : edge a = (v.val, u.val) ↔
        u = (⟨a.2.1, hr.1.2.1⟩ : Fin n) ∧ src a = v.val := by
      simp [edge, src, Fin.ext_iff, eq_comm, and_comm]
    unfold value volume at *
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, hi, ho, h₁, h₂,
      ite_and, amount]
    simp


private theorem sound {i : Inst} {w : Cert} (h : Valid i w) :
    WellFormed i ∧ IntegralFlowHomologousArcsFeasible i := by
  obtain ⟨hs, ht, hR, hd, ha, hal, hh, hb, ⟨bt, hbt, et⟩, hc⟩ := h
  have nd : (arcs i).Nodup := (distinct_iff _).mp hd
  obtain ⟨he, hle⟩ := aligned_values hal
  change arcs i = w.1.map edge at he
  have nw : (w.1.map edge).Nodup := he ▸ nd
  have hr : ∀ e ∈ arcs i, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 := by
    intro e hem
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp hem
    exact ⟨(ha a ham).1, (ha a ham).2.1, (ha a ham).2.2.1⟩
  have hw := hr
  rw [he] at hw
  refine ⟨⟨⟨nd, hr⟩, fun a ham => (ha a ham).2.2.2, hs, ht, hR, ?_⟩,
    hs, ht, fun u v => value w.1 u v, ⟨fun _ _ => Nat.cast_nonneg _, ?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    obtain ⟨a, ham, b, hbm, ea, eb, -⟩ := hh p hp
    rw [he, ← ea, ← eb]
    exact ⟨List.mem_map_of_mem ham, List.mem_map_of_mem hbm⟩
  · intro u v
    dsimp only
    rw [capacity_value i nd]
    exact Nat.cast_le.mpr (hle _ _)
  · intro v hvs hvt
    obtain ⟨hi, ho⟩ := sums hw v
    rw [← Nat.cast_sum, ← Nat.cast_sum, hi, ho]
    apply congrArg (Nat.cast : ℕ → ℝ)
    by_cases hv : ∃ b ∈ w.2.1, b.1 = v.val
    · obtain ⟨b, hbm, e⟩ := hv
      obtain ⟨h1, h2, h3, -⟩ := hb b hbm
      have eq := h3 (fun h => hvs (Fin.ext (e.symm.trans h)))
        (fun h => hvt (Fin.ext (e.symm.trans h)))
      rw [counts_total h1, counts_total h2, e] at eq
      exact eq
    · have hz (a : Row) (ham : a ∈ w.1) : a.1 ≠ v.val ∧ a.2.1 ≠ v.val := by
        obtain ⟨⟨b, hbm, eb⟩, c, hcm, ec⟩ := hc a ham
        exact ⟨fun h => hv ⟨b, hbm, eb.trans h⟩, fun h => hv ⟨c, hcm, ec.trans h⟩⟩
      unfold volume
      apply congrArg List.sum
      apply List.map_congr_left
      intro a ham
      simp [amount, src, dst, (hz a ham).1, (hz a ham).2]
  · intro p hp u v u' v' huv huv'
    obtain ⟨a, ham, b, hbm, ea, eb, ef⟩ := hh p hp
    obtain ⟨eu, ev⟩ := Prod.mk.inj (huv.trans ea.symm)
    obtain ⟨eu', ev'⟩ := Prod.mk.inj (huv'.trans eb.symm)
    dsimp only
    rw [eu, ev, eu', ev', value_mem nw ham, value_mem nw hbm, ef]
  · obtain ⟨hi, ho⟩ := sums hw (⟨_, ht⟩ : Fin i.1)
    obtain ⟨h1, h2, -, h3⟩ := hb bt hbt
    have hk := (h3 et).1.le.trans (h3 et).2
    rw [counts_total h1, counts_total h2, et] at hk
    rw [le_sub_iff_add_le, ← Nat.cast_sum, ← Nat.cast_sum, hi, ho, ← Nat.cast_add]
    exact Nat.cast_le.mpr hk


private def book (l : List Row) (v : ℕ) : Account :=
  (v, traceOf dst v l, traceOf src v l)

private def certificate (i : Inst) (l : List Row) : Cert :=
  (l, (i.2.2.2.1 :: (l.map src ++ l.map dst)).map (book l),
    i.2.2.2.2.1 + volume src i.2.2.2.1 l)

private theorem complete {i : Inst} (hw : WellFormed i)
    (hf : IntegralFlowHomologousArcsFeasible i) :
    ∃ l, Valid i (certificate i l) ∧
      Aligned (fun a b => edge a = edge b ∧ b.2.2 ≤ a.2.2) i.2.1 l := by
  obtain ⟨⟨nd, hr⟩, hp, hs, ht, hR, hh⟩ := hw
  obtain ⟨_, _, f, ⟨-, hcap, hcons⟩, heq, hnet⟩ := hf
  let g (u v : ℕ) := if hu : u < i.1 then if hv : v < i.1 then f ⟨u, hu⟩ ⟨v, hv⟩ else 0 else 0
  have gf (u v : Fin i.1) : g u v = f u v := by simp [g]
  have gc (u v : ℕ) : g u v ≤ capacity i u v := by
    unfold g
    split
    · split
      · exact Nat.cast_le (α := ℝ) |>.mp (hcap _ _)
      · exact Nat.zero_le _
    · exact Nat.zero_le _
  let fill (a : Row) : Row := (a.1, a.2.1, g a.1 a.2.1)
  let l := i.2.1.map fill
  have em : l.map edge = arcs i := by simp [l, fill, edge, arcs, Function.comp_def]
  have nl : (l.map edge).Nodup := em.symm ▸ nd
  have hv (u v : ℕ) : value l u v = g u v := by
    by_cases h : (u, v) ∈ arcs i
    · obtain ⟨a, ha, e⟩ := List.mem_map.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact value_mem nl (List.mem_map_of_mem ha (f := fill))
    · have hz := gc u v
      rw [capacity_value _ nd, value_absent _ _ _ h] at hz
      rw [value_absent _ _ _ (by rw [em]; exact h)]
      exact (Nat.eq_zero_of_le_zero hz).symm
  have hal : Aligned (fun a b => edge a = edge b ∧ b.2.2 ≤ a.2.2) i.2.1 l := by
    refine ⟨by simp [l], ?_⟩
    intro z hz
    have ha := (List.of_mem_zip hz).1
    have ez : z.2 = fill z.1 := by
      unfold l at hz
      generalize i.2.1 = as at hz
      clear ha
      induction as with
      | nil => simp at hz
      | cons a as ih =>
        rw [List.map_cons, List.zip_cons_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · rfl
        · exact ih hz
    rw [ez]
    have hc := gc z.1.1 z.1.2.1
    rw [capacity_value _ nd, value_mem nd ha] at hc
    exact ⟨rfl, hc⟩
  have hl : ∀ e ∈ l.map edge, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 := by rw [em]; exact hr
  have flow (v : Fin i.1) :
      (∑ u, (f u v : ℝ)) = (volume dst v l : ℝ) ∧
      (∑ u, (f v u : ℝ)) = (volume src v l : ℝ) := by
    obtain ⟨hi, ho⟩ := sums hl v
    simp only [hv, gf] at hi ho
    rw [← Nat.cast_sum, ← Nat.cast_sum, hi, ho]
    exact ⟨rfl, rfl⟩
  refine ⟨l, ⟨hs, ht, hR, (distinct_iff _).mpr nd, ?_, hal, ?_, ?_, ?_, ?_⟩, hal⟩
  · intro a ha
    obtain ⟨h1, h2, h3⟩ := hr (edge a) (List.mem_map_of_mem ha)
    exact ⟨h1, h2, h3, hp a ha⟩
  · intro p hpm
    obtain ⟨h1, h2⟩ := hh p hpm
    obtain ⟨a, ha, ea⟩ := List.mem_map.mp h1
    obtain ⟨b, hb, eb⟩ := List.mem_map.mp h2
    obtain ⟨au, av, -⟩ := hr _ (List.mem_map_of_mem ha)
    obtain ⟨bu, bv, -⟩ := hr _ (List.mem_map_of_mem hb)
    refine ⟨fill a, List.mem_map_of_mem ha, fill b, List.mem_map_of_mem hb, ea, eb, ?_⟩
    change g a.1 a.2.1 = g b.1 b.2.1
    change a.1 < i.1 at au
    change a.2.1 < i.1 at av
    change b.1 < i.1 at bu
    change b.2.1 < i.1 at bv
    simpa [g, au, av, bu, bv] using heq p hpm ⟨_, au⟩ ⟨_, av⟩ ⟨_, bu⟩ ⟨_, bv⟩ ea eb
  · intro b hb
    obtain ⟨v, hm, rfl⟩ := List.mem_map.mp hb
    have hvi : v < i.1 := by
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ht
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
        exact (hl _ (List.mem_map_of_mem ha)).1
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
        exact (hl _ (List.mem_map_of_mem ha)).2.1
    refine ⟨counts_trace dst v l, counts_trace src v l, ?_, ?_⟩
    · intro hvs hvt
      have hc := hcons ⟨v, hvi⟩ (fun h => hvs (congrArg Fin.val h))
        (fun h => hvt (congrArg Fin.val h))
      rw [(flow _).1, (flow _).2] at hc
      simpa only [book, counts_total (counts_trace _ _ _)] using (Nat.cast_injective hc)
    · intro he
      change v = i.2.2.2.1 at he
      subst v
      rw [le_sub_iff_add_le, (flow _).1, (flow _).2, ← Nat.cast_add] at hnet
      simp only [book, certificate, counts_total (counts_trace _ _ _)]
      exact ⟨by trivial, Nat.cast_le.mp hnet⟩
  · exact ⟨book l _, List.mem_map_of_mem List.mem_cons_self, rfl⟩
  · intro a ha
    exact ⟨⟨book l (src a), List.mem_map_of_mem (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_map_of_mem ha))), rfl⟩,
      ⟨book l (dst a), List.mem_map_of_mem (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_map_of_mem ha))), rfl⟩⟩


omit [BitstringEncoding B] [BitstringEncoding C] in
private theorem aligned_mem {p : B → C → Prop} {l : List B} {m : List C} (h : Aligned p l m) :
    ∀ b ∈ m, ∃ a ∈ l, p a b := by
  intro b hb
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have hi : j < l.length := h.1.symm ▸ hj
  have he : j < (l.zip m).length := by simp [hi, hj]
  exact ⟨l[j], List.getElem_mem _, by simpa using h.2 _ (List.getElem_mem he)⟩

private theorem capSize_of_decode (b : Bits) (a : Row) (h : bitDecode b = some a) :
    a.2.2.size ≤ b.length := by
  obtain ⟨u, v, c⟩ := a
  obtain ⟨p, r, rfl, -, hr⟩ := decoded_pair_parts h
  obtain ⟨q, r', rfl, -, hr'⟩ := decoded_pair_parts hr
  have := size_decodeNat_le r'
  rw [show decodeNat r' = c from Option.some.inj hr'] at this
  simp only [List.length_append, length_delimit]
  omega

private theorem inst_bounds {x : Bits} {i : Inst} (hi : bitDecode x = some i) :
    i.1.size ≤ x.length + 1 ∧ i.2.1.length ≤ x.length ∧
      (∀ a ∈ i.2.1, a.2.2.size ≤ x.length) ∧ i.2.2.2.2.1.size ≤ x.length + 1 := by
  obtain ⟨n, A, s, t, R, H⟩ := i
  obtain ⟨p0, r0, rfl, h0, h1⟩ := decoded_pair_parts hi
  obtain ⟨p1, r1, rfl, h2, h3⟩ := decoded_pair_parts h1
  obtain ⟨p2, r2, rfl, -, h4⟩ := decoded_pair_parts h3
  obtain ⟨p3, r3, rfl, -, h5⟩ := decoded_pair_parts h4
  obtain ⟨p4, r4, rfl, h6, -⟩ := decoded_pair_parts h5
  have e0 := size_decodeNat_le p0
  rw [show decodeNat p0 = n from Option.some.inj h0] at e0
  have e1 := decoded_list_length_le h2
  have e2 := sum_le_of_decode (fun a : Row => a.2.2.size) capSize_of_decode h2
  have e3 := size_decodeNat_le p4
  rw [show decodeNat p4 = R from Option.some.inj h6] at e3
  simp only [List.length_append, length_delimit]
  refine ⟨by omega, by omega, fun a ha => ?_, by omega⟩
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : Row => a.2.2.size) ha)
  omega

private theorem amount_le (side : Row → ℕ) (v : ℕ) (a : Row) : amount side v a ≤ a.2.2 := by
  unfold amount
  split <;> omega

private theorem volume_le (side : Row → ℕ) (v : ℕ) (l : List Row) :
    volume side v l ≤ (l.map fun a => a.2.2).sum := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    have h := amount_le side v a
    change amount side v a + volume side v l ≤ a.2.2 + (l.map fun a => a.2.2).sum
    omega

private theorem trace_le (side : Row → ℕ) (v : ℕ) (l : List Row) :
    ∀ z ∈ traceOf side v l, z.1 ≤ (l.map fun a => a.2.2).sum ∧
      z.2 ≤ (l.map fun a => a.2.2).sum := by
  induction l with
  | nil => simp [traceOf]
  | cons a l ih =>
    intro z hz
    rw [traceOf, List.mem_cons] at hz
    have hs : (List.map (fun a : Row => a.2.2) (a :: l)).sum =
        a.2.2 + (l.map fun a => a.2.2).sum := List.sum_cons
    rw [hs]
    rcases hz with rfl | hz
    · have h1 := amount_le side v a
      have h2 := volume_le side v (a :: l)
      rw [hs] at h2
      exact ⟨by dsimp only; omega, h2⟩
    · have := ih z hz
      omega

private theorem length_traceOf (side : Row → ℕ) (v : ℕ) (l : List Row) :
    (traceOf side v l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [traceOf, List.length_cons, ih, List.length_cons]

private theorem certificate_length {x : Bits} {i : Inst} {l : List Row}
    (hi : bitDecode x = some i) (hw : WellFormed i) (hlen : i.2.1.length = l.length)
    (hb : ∀ b ∈ l, ∃ a ∈ i.2.1, edge a = edge b ∧ b.2.2 ≤ a.2.2) :
    (bitEncode (certificate i l)).length ≤ 1000 * (x.length + 1) ^ 3 := by
  obtain ⟨hn, hA, hc, hR⟩ := inst_bounds hi
  obtain ⟨⟨-, hr⟩, -, -, ht, -, -⟩ := hw
  set N := x.length with hN
  set P := 2 ^ (N + 1) with hP
  have hnP : i.1 < P := Nat.size_le.mp hn
  have hRP : i.2.2.2.2.1 < P := Nat.size_le.mp hR
  have hrow (b : Row) (hbm : b ∈ l) : b.1 < P ∧ b.2.1 < P ∧ b.2.2 < P := by
    obtain ⟨a, ha, he, hle⟩ := hb b hbm
    have := hr (edge a) (List.mem_map_of_mem ha)
    rw [he] at this
    have hca := Nat.size_le.mp ((hc a ha).trans (Nat.le_succ N))
    exact ⟨this.1.trans hnP, this.2.1.trans hnP, hle.trans_lt hca⟩
  have hL : l.length ≤ N := hlen ▸ hA
  have hF : (l.map fun a => a.2.2).sum ≤ N * P := by
    have := List.sum_le_length_nsmul (l.map fun a => a.2.2) P (by
      intro y hy
      obtain ⟨b, hbm, rfl⟩ := List.mem_map.mp hy
      exact (hrow b hbm).2.2.le)
    rw [List.length_map, smul_eq_mul] at this
    exact this.trans (Nat.mul_le_mul_right _ hL)
  have hV : (N + 1) * P < 2 ^ (2 * N + 2) := by
    rw [show 2 * N + 2 = (N + 1) + (N + 1) by omega, pow_add]
    exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
  have hnat (v : ℕ) (hv : v ≤ (N + 1) * P) : (bitEncode v).length ≤ 2 * N + 2 := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact Nat.size_le.mpr (hv.trans_lt hV)
  have hNP : N * P ≤ (N + 1) * P := Nat.mul_le_mul_right _ (Nat.le_succ N)
  have hPV : P ≤ (N + 1) * P := Nat.le_mul_of_pos_left _ (Nat.succ_pos N)
  have hrows : (bitEncode l).length ≤ N * (20 * N + 25) := by
    refine (length_bitEncode_list_le (l := l) (m := 10 * N + 12) fun b hbm => ?_).trans
      (Nat.mul_le_mul hL (by omega))
    obtain ⟨h1, h2, h3⟩ := hrow b hbm
    obtain ⟨u, v, f⟩ := b
    simp only [length_bitEncode_prod]
    have := hnat u (h1.le.trans hPV)
    have := hnat v (h2.le.trans hPV)
    have := hnat f (h3.le.trans hPV)
    omega
  have htr (side : Row → ℕ) (v : ℕ) :
      (bitEncode (traceOf side v l)).length ≤ N * (12 * N + 15) := by
    refine (length_bitEncode_list_le (l := traceOf side v l) (m := 6 * N + 7) fun z hz => ?_).trans
      (Nat.mul_le_mul (by rw [length_traceOf]; exact hL) (by omega))
    obtain ⟨h1, h2⟩ := trace_le side v l z hz
    rw [length_bitEncode_prod]
    have := hnat _ ((h1.trans hF).trans hNP)
    have := hnat _ ((h2.trans hF).trans hNP)
    omega
  have hvert : ∀ v ∈ i.2.2.2.1 :: (l.map src ++ l.map dst), v < P := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ht.trans hnP
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨b, hbm, rfl⟩ := List.mem_map.mp hv
      exact (hrow b hbm).1
    · obtain ⟨b, hbm, rfl⟩ := List.mem_map.mp hv
      exact (hrow b hbm).2.1
  have haccs : (bitEncode ((i.2.2.2.1 :: (l.map src ++ l.map dst)).map (book l))).length ≤
      (2 * N + 1) * (2 * (4 * N + 6 + 3 * (N * (12 * N + 15))) + 1) := by
    refine (length_bitEncode_list_le (m := 4 * N + 6 + 3 * (N * (12 * N + 15)))
      fun z hz => ?_).trans
      (Nat.mul_le_mul (by simp only [List.length_map, List.length_cons, List.length_append]; omega)
        le_rfl)
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
    simp only [book, length_bitEncode_prod]
    have := hnat _ ((hvert v hv).le.trans hPV)
    have := htr dst v
    have := htr src v
    omega
  have hk : (bitEncode (i.2.2.2.2.1 + volume src i.2.2.2.1 l)).length ≤ 2 * N + 2 := by
    refine hnat _ ?_
    have := (volume_le src i.2.2.2.1 l).trans hF
    have : (N + 1) * P = P + N * P := by ring
    omega
  simp only [certificate, length_bitEncode_prod]
  have hbig : 2 * (N * (20 * N + 25)) + 1 +
      (2 * ((2 * N + 1) * (2 * (4 * N + 6 + 3 * (N * (12 * N + 15))) + 1)) + 1 + (2 * N + 2)) ≤
      1000 * (N + 1) ^ 3 := by
    nlinarith [Nat.zero_le (N ^ 3), Nat.zero_le (N ^ 2), Nat.zero_le N]
  omega

private theorem memNP : integralFlowHomologousArcsDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have hp : PolyDecodable (ℕ × ℕ) := polyDecodable_prod hn hn
  have hrow : PolyDecodable Row := polyDecodable_prod hn hp
  have htr : PolyDecodable Trace := polyDecodable_list hp
  have hi : PolyDecodable Inst :=
    (polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list hrow)
      (polyDecodable_prod hn (polyDecodable_prod hn
        (polyDecodable_prod hn (polyDecodable_list (polyDecodable_prod hp hp)))))))
  have hc : PolyDecodable Cert :=
    (polyDecodable_prod (polyDecodable_list hrow)
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod htr htr)))
        hn))
  refine DecodedInputTests.mem_NP_of_checks (check := Valid)
    (good := fun i => WellFormed i ∧ IntegralFlowHomologousArcsFeasible i)
    hi hc (Polynomial.C 1000 * (Polynomial.X + 1) ^ 3)
    (fun x => ?_) testValid (fun _ _ => sound) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := Inst) x <;> simp [integralFlowHomologousArcsDec, hx]
  · obtain ⟨l, hv, hal⟩ := complete h.1 h.2
    exact ⟨certificate i l, hv, by simpa using certificate_length hx h.1 hal.1 (aligned_mem hal)⟩

end Helpers

/-- **INTEGRAL FLOW WITH HOMOLOGOUS ARCS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem integralFlowHomologousArcs_mem_NP :
    integralFlowHomologousArcsDec ∈ Cslib.Complexity.NP
    := memNP

end MetaMathlibExt.Complexity.NPComplete.IntegralFlowHomologousArcs
