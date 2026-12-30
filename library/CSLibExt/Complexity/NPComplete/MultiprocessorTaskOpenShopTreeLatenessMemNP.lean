/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTreeLatenessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.NatPair
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolyTimeKit.NatArith
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Nodup

/-!
# MPT open shop with tree precedence and unit times belongs to NP

The certificate contains start times, a reachability matrix and a list of numbers supplying
indices and intermediate sums. The schedule itself orders the jobs along arcs, so the local
recurrence for reachability has a unique solution. This lets the verifier check the tree condition
on immediate predecessors, even when the input includes redundant arcs. As in the imported
`WellFormed`, each stage must have a nonempty machine set.

The verifier uses only bounded quantification over lists, projections, lookups and binary
arithmetic tests. We compose these tests on raw frames, requiring agreement on every successful
decode, not only on canonical encodings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTreeLateness

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open Cslib.Complexity.PolyTimeKit (size_add_le size_le_self)
open MultiprocessorTaskFlowShopTreeLateness
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open UnitFlowShopPrecedenceMakespan (Prec PrecWellFormed UnitJobs)
open MultiprocessorTaskOpenShopPrecedenceMakespan
  (IsMPTOpenShopSchedule IsMPTOpenShopPrecedenceSchedule)

/-! ### The certificate and its checks -/

private abbrev Input := MultiprocessorTaskFlowShopTreeLatenessInstance
private abbrev Table := List (List ℕ)
private abbrev Cert := List ℕ × Table × Table

-- A ragged certificate still denotes a total schedule and a total relation: missing entries
-- mean start time zero or no path. All constraints are checked on the instance's full ranges.
private def cell (m : Table) (j s : ℕ) : ℕ := (m.getD j []).getD s 0

-- Successor closure through the last index also supplies the list length.
private def Covers {B : Type} (u : List ℕ) (xs : List B) : Prop :=
  (∃ x ∈ u, x = 0) ∧ ∀ j ∈ u, j < xs.length → ∃ k ∈ u, j + (1 + 0) = k

private def Each {B : Type} (u : List ℕ) (xs : List B) (P : ℕ → Prop) : Prop :=
  ∀ j ∈ u, j < xs.length → P j

private theorem Covers.mem {B : Type} {u : List ℕ} {xs : List B} (h : Covers u xs)
    {j : ℕ} (hj : j ≤ xs.length) : j ∈ u := by
  induction j with
  | zero => simpa using h.1
  | succ j ih =>
    obtain ⟨k, hk, rfl⟩ := h.2 j (ih (by omega)) hj
    exact hk

private theorem each_iff {B : Type} {u : List ℕ} {xs : List B} (h : Covers u xs) {P : ℕ → Prop} :
    Each u xs P ↔ ∀ j : Fin xs.length, P j :=
  ⟨fun H j => H _ (h.mem j.isLt.le) j.isLt, fun H j _ hj => H ⟨j, hj⟩⟩

private def Same (l r : List ℕ) : Prop :=
  (∀ a ∈ l, ∃ b ∈ r, a = b) ∧ ∀ b ∈ r, ∃ a ∈ l, b = a

private def Shape (i : Input) (u : List ℕ) : Prop :=
  0 < i.2.2.1.length ∧ 0 < i.2.1.length ∧
  (∀ m ∈ i.2.1, (∀ x ∈ m, x < i.1) ∧ 0 < m.length) ∧
  (Each u i.2.1 fun s => Each u i.2.1 fun t =>
    Same (i.2.1.getD s []) (i.2.1.getD t []) → s = t) ∧
  (∃ r ∈ u, i.2.1.length = r ∧ ∀ j ∈ i.2.2.1, j.1.length = r ∧ ∀ p ∈ j.1, p = 1) ∧
  ∀ e ∈ i.2.2.2.1, e.1 < i.2.2.1.length ∧ e.2 < i.2.2.1.length

private def Arc (i : Input) (j k : ℕ) : Prop :=
  ∃ e ∈ i.2.2.2.1, e.1 = j ∧ e.2 = k

private def Separate (i : Input) (u : List ℕ) (m : Table) : Prop :=
  (Each u i.2.2.1 fun j => Each u i.2.1 fun s => Each u i.2.1 fun t =>
    ¬ s = t → ¬ cell m j s = cell m j t) ∧
  (Each u i.2.2.1 fun j => Each u i.2.1 fun s => Each u i.2.2.1 fun k => Each u i.2.1 fun t =>
    ¬ (j = k ∧ s = t) →
    (∃ x ∈ i.2.1.getD s [], ∃ y ∈ i.2.1.getD t [], x = y) → ¬ cell m j s = cell m k t) ∧
  Each u i.2.2.1 fun j => Each u i.2.2.1 fun k => Arc i j k →
    Each u i.2.1 fun t => Each u i.2.1 fun s => cell m j s < cell m k t

-- `p` sums the two positive parts. Subtracting the two negative parts must give a
-- nonnegative deadline `d` strictly above each start time of this unit-time job.
private def InTime (i : Input) (u : List ℕ) (m : Table) : Prop :=
  Each u i.2.2.1 fun j => ∃ d ∈ u, ∃ p ∈ u,
    (i.2.2.1.getD j ([], 0, 0)).2.1 + (i.2.2.2.2.1 + 0) = p ∧
    d + ((i.2.2.1.getD j ([], 0, 0)).2.2 + i.2.2.2.2.2) = p ∧
    Each u i.2.1 fun s => cell m j s < d

private def Reaches (r : Table) (j k : ℕ) : Prop := cell r j k = 1

private def Closed (i : Input) (u : List ℕ) (r : Table) : Prop :=
  Each u i.2.2.1 fun j => Each u i.2.2.1 fun k =>
    (Reaches r j k ↔ Arc i j k ∨
      ¬ Each u i.2.2.1 (fun c => ¬ (Reaches r j c ∧ Arc i c k)))

private def CoverArc (i : Input) (u : List ℕ) (r : Table) (j k : ℕ) : Prop :=
  Reaches r j k ∧ Each u i.2.2.1 fun c => ¬ (Reaches r j c ∧ Reaches r c k)

private def Tree (i : Input) (u : List ℕ) (r : Table) : Prop :=
  (Each u i.2.2.1 fun j => Each u i.2.2.1 fun a => Each u i.2.2.1 fun b =>
    CoverArc i u r j a → CoverArc i u r j b → a = b) ∨
  (Each u i.2.2.1 fun j => Each u i.2.2.1 fun a => Each u i.2.2.1 fun b =>
    CoverArc i u r a j → CoverArc i u r b j → a = b)

private def Pass (i : Input) (c : Cert) : Prop :=
  Covers c.1 i.2.2.1 ∧ Covers c.1 i.2.1 ∧ Shape i c.1 ∧ Separate i c.1 c.2.1 ∧
  InTime i c.1 c.2.1 ∧ Closed i c.1 c.2.2 ∧ Tree i c.1 c.2.2

-- Each bounded quantifier extends the context by one frame. Outer data remain projections.
private theorem test_pass : Test (fun x : Input × Cert => Pass x.1 x.2) := by
  unfold Pass Covers Shape Same Separate InTime Closed Tree CoverArc Reaches Arc Each cell
  simp only [iff_iff_implies_and_implies]
  with_reducible
    repeat' first
      | apply Test.and | apply Test.or | apply Test.not | apply Test.all | apply Test.ex
      | apply Test.imp | apply Test.eq | apply Test.lt | apply Readable.input
      | apply Readable.const | apply Readable.get | apply Readable.len | apply Readable.add
      | apply Readable.fst | apply Readable.snd

/-! ### Correctness of the checks -/

private theorem getD_fin {B : Type} (xs : List B) (j : Fin xs.length) (d : B) :
    xs.getD j d = xs.get j := List.getD_eq_getElem _ _ j.isLt

private theorem same_iff (l r : List ℕ) : Same l r ↔ l.toFinset = r.toFinset := by
  rw [Finset.ext_iff]
  simp [Same]
  grind

private theorem distinct_iff (l : Table) :
    (∀ s t : Fin l.length, (l.get s).toFinset = (l.get t).toFinset → s = t) ↔
      (l.map List.toFinset).Nodup := by
  rw [List.nodup_iff_injective_get, Function.Injective]
  simp [Fin.forall_iff, List.get_eq_getElem]

private def Basic (i : Input) : Prop :=
  i.2.2.1 ≠ [] ∧ StagesWellFormed i.1 i.2.1 ∧ (∀ m ∈ i.2.1, m ≠ []) ∧
    UnitJobs i.2.1.length (i.2.2.1.map Prod.fst) ∧
    ∀ e ∈ i.2.2.2.1, e.1 < i.2.2.1.length ∧ e.2 < i.2.2.1.length

private theorem shape_iff {i : Input} {u : List ℕ} (hs : Covers u i.2.1) :
    Shape i u ↔ Basic i := by
  simp only [Shape, each_iff hs, getD_fin, same_iff, Fin.val_inj, distinct_iff, Basic,
    StagesWellFormed, UnitJobs, List.length_pos_iff, List.forall_mem_map]
  constructor
  · rintro ⟨hj, hm, h, hd, ⟨_, _, rfl, hp⟩, he⟩
    exact ⟨hj, ⟨hm, fun m h' => (h m h').1, hd⟩, fun m h' => (h m h').2, hp, he⟩
  · rintro ⟨hj, ⟨hm, hx, hd⟩, h, hp, he⟩
    exact ⟨hj, hm, fun m h' => ⟨hx m h', h m h'⟩, hd, ⟨_, hs.mem le_rfl, rfl, hp⟩, he⟩

private def starts (i : Input) (m : Table) (j : Fin i.2.2.1.length) (s : Fin i.2.1.length) : ℕ :=
  cell m j s

private theorem arc_iff (i : Input) (j k : Fin i.2.2.1.length) :
    Arc i j k ↔ Prec i.2.2.2.1 j k := by
  simp [Arc, Prec]

private theorem separate_iff {i : Input} {u : List ℕ} {m : Table}
    (hj : Covers u i.2.2.1) (hs : Covers u i.2.1) :
    Separate i u m ↔ IsMPTOpenShopPrecedenceSchedule i.2.1 i.2.2.2.1 (starts i m) := by
  simp only [Separate, each_iff hj, each_iff hs, arc_iff, getD_fin, Fin.val_inj,
    IsMPTOpenShopPrecedenceSchedule, IsMPTOpenShopSchedule, Prod.mk.injEq,
    completionTime, Finset.sup_le_iff, Finset.mem_univ, forall_const, Nat.succ_le_iff,
    starts, ne_eq, and_assoc]
  simp

private abbrev Job (i : Input) := Fin i.2.2.1.length
private abbrev Stage (i : Input) := Fin i.2.1.length
private abbrev Schedule (i : Input) := Job i → Stage i → ℕ

private def Exact (i : Input) (r : Table) : Prop :=
  ∀ j k : Job i, Reaches r j k ↔ Relation.TransGen (Prec i.2.2.2.1) j k

private theorem closed_iff {i : Input} {u : List ℕ} {r : Table} (hj : Covers u i.2.2.1)
    (f : Job i → ℕ) (hf : ∀ j k, Prec i.2.2.2.1 j k → f j < f k) :
    Closed i u r ↔ Exact i r := by
  simp only [Closed, each_iff hj, arc_iff, not_forall, not_not]
  constructor
  · intro h j k
    constructor
    · induction k using (measure f).wf.induction with
      | h k ih =>
        intro hk
        rcases (h j k).mp hk with he | ⟨c, hc, he⟩
        · exact .single he
        · exact .tail (ih c (hf c k he) hc) he
    · intro hpath
      induction hpath with
      | single he => exact (h _ _).mpr (.inl he)
      | tail _ he ih => exact (h _ _).mpr (.inr ⟨_, ih, he⟩)
  · intro h j k
    unfold Exact at h
    simp only [h]
    exact Relation.transGen_iff _ _ _

private theorem tree_iff {i : Input} {u : List ℕ} {r : Table} (hj : Covers u i.2.2.1)
    (hr : Exact i r) : Tree i u r ↔ IsTreePrecedence i.2.2.1.length i.2.2.2.1 := by
  unfold Exact at hr
  simp only [Tree, CoverArc, each_iff hj, hr, Fin.val_inj, IsTreePrecedence, ImmediatePredecessor]

private theorem order_of_schedule {i : Input} {σ : Schedule i} (hb : Basic i)
    (hσ : IsMPTOpenShopPrecedenceSchedule i.2.1 i.2.2.2.1 σ) :
    ∃ f : Job i → ℕ, ∀ j k, Prec i.2.2.2.1 j k → f j < f k := by
  let s : Stage i := ⟨0, List.length_pos_iff.mpr hb.2.1.1⟩
  refine ⟨fun j => σ j s, fun j k he => ?_⟩
  exact Nat.lt_of_succ_le ((Finset.le_sup (f := fun t => σ j t + 1)
    (Finset.mem_univ s)).trans (hσ.2 j k he s))

private def pos (i : Input) (j : Job i) : ℕ := (i.2.2.1.get j).2.1 + i.2.2.2.2.1

private def deadline (i : Input) (j : Job i) : ℕ :=
  pos i j - ((i.2.2.1.get j).2.2 + i.2.2.2.2.2)

private def Timely (i : Input) (σ : Schedule i) : Prop :=
  ∀ j, (completionTime (fun _ _ => 1) σ j : ℤ) - dueDate i j ≤ bound i

private theorem time_spec {i : Input} {u : List ℕ} {m : Table} (hj : Covers u i.2.2.1)
    (hs : Covers u i.2.1) : InTime i u m ↔ Timely i (starts i m) ∧
      ∀ j, deadline i j ∈ u ∧ pos i j ∈ u := by
  simp only [InTime, each_iff hj, each_iff hs, getD_fin, Nat.add_zero, Timely, dueDate, bound,
    deadline, pos]
  rw [← forall_and]
  apply forall_congr'
  intro j
  have h (d : ℕ) : (∀ s : Stage i, cell m j s < d) ↔
      completionTime (fun _ _ => 1) (starts i m) j ≤ d := by
    simp [completionTime, starts, Finset.sup_le_iff]
  simp only [h]
  constructor
  · rintro ⟨d, hd, p, hp, rfl, he, hle⟩
    exact ⟨by omega, by convert hd using 1; omega, hp⟩
  · rintro ⟨hle, hd, hp⟩
    exact ⟨_, hd, _, hp, rfl, by omega, by omega⟩

private theorem sound {i : Input} {c : Cert} (h : Pass i c) :
    WellFormed i ∧ MultiprocessorTaskOpenShopTreeLatenessFeasible i := by
  obtain ⟨hj, hs, hb, hσ, ht, hc, ht'⟩ := h
  have hb' := (shape_iff hs).mp hb
  have hσ' := (separate_iff hj hs).mp hσ
  obtain ⟨f, hf⟩ := order_of_schedule hb' hσ'
  have hr := (closed_iff hj f hf).mp hc
  obtain ⟨hne, hm, hn, hp, he⟩ := hb'
  refine ⟨⟨hne, hm, hn, hp, ⟨he, ?_⟩, (tree_iff hj hr).mp ht'⟩,
    starts i c.2.1, hσ', ((time_spec hj hs).mp ht).1⟩
  intro j hcycle
  have hlt := Relation.TransGen.lift (p := (· < ·)) f hf j j hcycle
  rw [Relation.transGen_eq_self] at hlt
  exact lt_irrefl (f j) hlt

/-! ### Constructing a short witness -/

private def numbers (i : Input) : List ℕ :=
  List.range (max i.2.1.length i.2.2.1.length + 1) ++
    List.ofFn (deadline i) ++ List.ofFn (pos i)

private theorem numbers_cover {B : Type} (i : Input) (xs : List B)
    (h : xs.length ≤ max i.2.1.length i.2.2.1.length) : Covers (numbers i) xs := by
  have H : ∀ j ≤ xs.length, j ∈ numbers i := by
    intro j hj
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_range.mpr (by omega)))
  exact ⟨⟨_, H 0 (Nat.zero_le _), rfl⟩, fun j _ hj => ⟨_, H (j + 1) hj, rfl⟩⟩

private def tabulate {n m : ℕ} (f : Fin n → Fin m → ℕ) : Table :=
  List.ofFn fun j => List.ofFn (f j)

private theorem cell_tabulate {n m : ℕ} (f : Fin n → Fin m → ℕ) (j : Fin n) (k : Fin m) :
    cell (tabulate f) j k = f j k := by
  simp [cell, tabulate, List.getD, j.isLt, k.isLt]

open Classical in
private noncomputable def flag (i : Input) (j k : Job i) : ℕ :=
  if Relation.TransGen (Prec i.2.2.2.1) j k then 1 else 0

private noncomputable def certificate (i : Input) (σ : Schedule i) : Cert :=
  (numbers i, tabulate σ, tabulate (flag i))

private theorem complete {i : Input} {σ : Schedule i} (hw : WellFormed i)
    (hσ : IsMPTOpenShopPrecedenceSchedule i.2.1 i.2.2.2.1 σ) (ht : Timely i σ) :
    Pass i (certificate i σ) := by
  obtain ⟨hn, hm, hne, hp, ⟨he, -⟩, htree⟩ := hw
  have hb : Basic i := ⟨hn, hm, hne, hp, he⟩
  obtain ⟨f, hf⟩ := order_of_schedule hb hσ
  have hj := numbers_cover i i.2.2.1 (le_max_right _ _)
  have hs := numbers_cover i i.2.1 (le_max_left _ _)
  have hr : Exact i (tabulate (flag i)) := by
    intro j k
    simp [Reaches, cell_tabulate, flag]
  have eq : starts i (tabulate σ) = σ := funext fun j => funext fun k => cell_tabulate σ j k
  refine ⟨hj, hs, (shape_iff hs).mpr hb, (separate_iff hj hs).mpr ?_,
    (time_spec hj hs).mpr ⟨?_, ?_⟩, (closed_iff hj f hf).mpr hr, (tree_iff hj hr).mpr htree⟩
  · exact eq.symm ▸ hσ
  · exact eq.symm ▸ ht
  · intro j
    exact ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩)),
      List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩)⟩

private theorem input_bounds {x : List Bool} {i : Input} (h : bitDecode x = some i) :
    i.2.1.length ≤ x.length ∧ i.2.2.1.length ≤ x.length ∧
      ∀ j, (pos i j).size ≤ x.length + 1 := by
  obtain ⟨a, y, rfl, -, hy⟩ := decoded_pair_parts h
  obtain ⟨b, z, rfl, hb, hz⟩ := decoded_pair_parts hy
  obtain ⟨c, t, rfl, hc, ht⟩ := decoded_pair_parts hz
  obtain ⟨d, w, rfl, -, hw⟩ := decoded_pair_parts ht
  have h₁ := decoded_list_length_le hb
  have h₂ := decoded_list_length_le hc
  have h₃ := NatPair.decoded_payload_length_le hw
  simp only [BinaryNatEncoding.length_encodeNat] at h₃
  have h₄ := sum_le_of_decode (fun job : List ℕ × ℕ × ℕ => job.2.1.size) (by
    intro v job hv
    obtain ⟨p, q, rfl, -, hq⟩ := decoded_pair_parts hv
    have hd := NatPair.decoded_payload_length_le hq
    simp only [BinaryNatEncoding.length_encodeNat] at hd
    refine ((Nat.le_add_right _ _).trans hd).trans ?_
    rw [List.length_append, length_delimit]
    omega) hc
  simp only [List.length_append, length_delimit]
  refine ⟨h₁.trans (by omega), h₂.trans (by omega), fun j => ?_⟩
  have h₅ := (List.le_sum_of_mem (List.mem_map_of_mem (f := fun job : List ℕ × ℕ × ℕ =>
    job.2.1.size) (List.get_mem i.2.2.1 j))).trans h₄
  unfold pos
  refine (size_add_le _ _).trans (Nat.add_le_add_right (max_le (h₅.trans ?_)
    (((Nat.le_add_right _ _).trans h₃).trans ?_)) 1) <;> omega

private theorem table_bound {n m y : ℕ} (f : Fin n → Fin m → ℕ) (hn : n ≤ y) (hm : m ≤ y)
    (hf : ∀ j k, (f j k).size ≤ y) :
    (bitEncode (tabulate f)).length ≤ listSize y (listSize y y) := by
  refine list_bound (by simpa [tabulate] using hn) ?_
  rw [tabulate, List.forall_mem_ofFn_iff]
  intro j
  refine list_bound (by simpa using hm) ?_
  simpa only [List.forall_mem_ofFn_iff, BinaryNatEncoding.length_bitEncode] using hf j

private theorem short {i : Input} {σ : Schedule i} {x : List Bool}
    (hx : bitDecode x = some i) (ht : Timely i σ) :
    (bitEncode (certificate i σ)).length ≤ 41 * (x.length + 1) ^ 3 := by
  obtain ⟨hs, hj, hp⟩ := input_bounds hx
  let y := x.length + 1
  have hσ (j : Job i) (s : Stage i) : (σ j s).size ≤ y := by
    have h := ht j
    unfold dueDate bound at h
    have h' : σ j s + 1 ≤ completionTime (fun _ _ => 1) σ j :=
      Finset.le_sup (f := fun t => σ j t + 1) (Finset.mem_univ s)
    exact (Nat.size_le_size (show σ j s ≤ pos i j by unfold pos; omega)).trans (hp j)
  have hnum : (numbers i).length ≤ 3 * y := by
    simp only [numbers, List.length_append, List.length_ofFn, List.length_range, y]
    omega
  have hu : (bitEncode (numbers i)).length ≤ listSize (3 * y) y := by
    refine list_bound hnum ?_
    simp only [numbers, List.forall_mem_append, List.forall_mem_ofFn_iff, List.mem_range,
      BinaryNatEncoding.length_bitEncode]
    refine ⟨⟨fun a ha => ?_, fun j => (Nat.size_le_size (Nat.sub_le _ _)).trans (hp j)⟩, hp⟩
    exact (size_le_self a).trans (by unfold y; omega)
  have hj' : i.2.2.1.length ≤ y := hj.trans (Nat.le_succ _)
  have hm := table_bound σ hj' (hs.trans (Nat.le_succ _)) hσ
  have hr := table_bound (flag i) hj' hj' (by
    intro j k
    unfold flag
    split <;> simp [y])
  refine (pair_bound hu (pair_bound hm hr)).trans ?_
  change _ ≤ 41 * y ^ 3
  unfold pairSize listSize
  have hy : 1 ≤ y := Nat.succ_pos _
  have hy₂ : y ≤ y * y := Nat.le_mul_of_pos_right _ hy
  have hy₃ : y * y ≤ y * y * y := Nat.le_mul_of_pos_right _ hy
  nlinarith only [hy, hy₂, hy₃]

/-- **`OMPT|tree; p_ij = 1|L_max` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multiprocessorTaskOpenShopTreeLateness_mem_NP :
    multiprocessorTaskOpenShopTreeLatenessDec ∈ Cslib.Complexity.NP := by
  classical
  have hi : PolyDecodable Input := by
    apply_rules [polyDecodable_prod, polyDecodable_list, polyDecodable_nat]
  have hc : PolyDecodable Cert := by
    apply_rules [polyDecodable_prod, polyDecodable_list, polyDecodable_nat]
  refine DecodedInputTests.mem_NP_of_checks (check := Pass)
    (good := fun i => WellFormed i ∧ MultiprocessorTaskOpenShopTreeLatenessFeasible i)
    hi hc (Polynomial.C 41 * (Polynomial.X + 1) ^ 3) (fun x => ?_)
    test_pass (fun _ _ h => sound h) ?_
  · cases hx : bitDecode (α := Input) x <;> simp [multiprocessorTaskOpenShopTreeLatenessDec, hx]
  · rintro x i hx ⟨hw, σ, hσ, ht⟩
    exact ⟨certificate i σ, complete hw hσ ht, by simpa using short (σ := σ) hx ht⟩

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTreeLateness
