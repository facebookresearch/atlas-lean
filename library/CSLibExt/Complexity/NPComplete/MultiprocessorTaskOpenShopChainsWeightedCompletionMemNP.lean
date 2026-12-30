/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.List.GetD
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin

/-!
# NP membership for two-machine unit-time MPT open shops with chains and weights

Rank the occupied start times, preserving strict comparisons and never delaying a job.
The certificate gives starts, upper bounds on completion times and a running budget.
The verifier checks the budget one job at a time, with binary arithmetic. It uses the
same completion bounds for precedence, so strict increase along arcs rules out cycles.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsWeightedCompletion

open MetaMathlibExt BitstringEncoding Computability BinaryNatEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod)
open DecodedInputTests
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open MultiprocessorTaskOpenShopPrecedenceMakespan
  (IsMPTOpenShopSchedule IsMPTOpenShopPrecedenceSchedule)
open UnitFlowShopPrecedenceMakespan (UnitJobs)

private abbrev Instance :=
  MultiprocessorTaskOpenShopChainsTardiness.MultiprocessorTaskOpenShopChainsTardinessInstance

-- Indices, a job-by-stage start matrix, completion bounds, and cumulative cost bounds.
-- Missing numeric entries denote zero; all checks use the same total lookups.
private abbrev Sheet := List ℕ × List (List ℕ) × List ℕ × List ℕ

-- A common list of indices covers all three input arrays, including their end positions.
private def Span (p : List ℕ) (n : ℕ) := 0 ∈ p ∧ ∀ j ∈ p, j < n → j + 1 ∈ p

private def Loop (p : List ℕ) (n : ℕ) (R : ℕ → Prop) := ∀ j ∈ p, j < n → R j

private def Layout (i : Instance) (p : List ℕ) :=
  i.1 = 2 ∧ 0 < i.2.1.length ∧ 0 < i.2.2.1.length ∧
  (∀ M ∈ i.2.1, ∀ k ∈ M, k < i.1) ∧
  (∀ r ∈ p, i.2.1.length = r → ∀ job ∈ i.2.2.1,
    job.1.length = r ∧ ∀ t ∈ job.1, t = 1) ∧
  Loop p i.2.1.length fun s => Loop p i.2.1.length fun t =>
    (∀ k ∈ i.2.1.getD s [], k ∈ i.2.1.getD t []) →
    (∀ k ∈ i.2.1.getD t [], k ∈ i.2.1.getD s []) → s = t

private def Arcs (i : Instance) (p : List ℕ) :=
  (∀ e ∈ i.2.2.2.1, e.1 < i.2.2.1.length ∧ e.2 < i.2.2.1.length) ∧
  Loop p i.2.2.2.1.length fun a => Loop p i.2.2.2.1.length fun b =>
    let u := i.2.2.2.1.getD a (0, 0)
    let v := i.2.2.2.1.getD b (0, 0)
    (u.1 = v.1 → a = b) ∧ (u.2 = v.2 → a = b)

private def slot (w : Sheet) (j s : ℕ) := (w.2.1.getD j []).getD s 0

private def Conflicts (i : Instance) (w : Sheet) :=
  Loop w.1 i.2.2.1.length fun j => Loop w.1 i.2.1.length fun s =>
  Loop w.1 i.2.2.1.length fun k => Loop w.1 i.2.1.length fun t =>
    slot w j s = slot w k t → (j = k → s = t) ∧
    ∀ m ∈ i.2.1.getD s [], m ∈ i.2.1.getD t [] → j = k ∧ s = t

private def Ledger (i : Instance) (w : Sheet) :=
  (Loop w.1 i.2.2.1.length fun j =>
    (Loop w.1 i.2.1.length fun s => slot w j s < w.2.2.1.getD j 0) ∧
    w.2.2.2.getD j 0 + (i.2.2.1.getD j ([], 0)).2 * w.2.2.1.getD j 0 ≤
      w.2.2.2.getD (j + 1) 0) ∧
  (∀ n ∈ w.1, i.2.2.1.length = n → w.2.2.2.getD n 0 ≤ i.2.2.2.2) ∧
  ∀ e ∈ i.2.2.2.1, Loop w.1 i.2.1.length fun s => w.2.2.1.getD e.1 0 ≤ slot w e.2 s

private def Valid (i : Instance) (w : Sheet) :=
  Span w.1 i.2.1.length ∧ Span w.1 i.2.2.1.length ∧ Span w.1 i.2.2.2.1.length ∧
  Layout i w.1 ∧ Arcs i w.1 ∧ Conflicts i w ∧ Ledger i w

-- Computations on possibly noncanonical fields. Correctness is required only on a
-- successful decode, but the time bound is unconditional, including inside a loop.
private theorem compiled : Checks (fun q : Instance × Sheet => Valid q.1 q.2) := by
  have mul {X : Type} [BitstringEncoding X] {a b : X → ℕ} (ha : Reads a) (hb : Reads b) :
      Reads (fun x => a x * b x) := by
    obtain ⟨r, hr, er⟩ := ha
    obtain ⟨s, hs, es⟩ := hb
    refine ⟨_, polyEncodeMul hr hs, fun h => ?_⟩
    rw [Option.some.inj (er h), Option.some.inj (es h)]
    exact bitDecode_bitEncode _
  unfold Valid Span Layout Arcs Conflicts Ledger Loop slot
  repeat' first
    | apply Checks.and
    | apply Checks.imp
    | apply Checks.all
    | apply Checks.mem
    | apply Checks.lengthEq
    | apply Decoded.Reads.ltLen
    | apply Checks.lt
    | apply Decoded.Reads.le
    | apply Checks.eq
    | apply Decoded.Reads.add
    | apply mul
    | apply Decoded.Reads.getD
    | exact Reads.self
    | apply Reads.const
    | apply Reads.fst
    | apply Reads.snd

private theorem Span.index {p : List ℕ} {n : ℕ} (h : Span p n) {j : ℕ} (hj : j ≤ n) :
    j ∈ p := by
  induction j with
  | zero => exact h.1
  | succ j ih => exact h.2 _ (ih (by omega)) hj

private theorem loop_iff {p : List ℕ} {n : ℕ} (h : Span p n) {R : ℕ → Prop} :
    Loop p n R ↔ ∀ j : Fin n, R j :=
  ⟨fun hr j => hr _ (h.index j.isLt.le) j.isLt, fun hr j _ hj => hr ⟨j, hj⟩⟩

private theorem nodupValues {A B : Type} (l : List A) (f : A → B) :
    (l.map f).Nodup ↔ ∀ s t : Fin l.length, f (l.get s) = f (l.get t) → s.val = t.val := by
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro h s t e
    have hst := @h ⟨s.val, by simp⟩ ⟨t.val, by simp⟩ (by simpa using e)
    exact congrArg (@Fin.val (l.map f).length) hst
  · intro h s t e
    exact Fin.ext (h ⟨s.val, by simpa using s.isLt⟩ ⟨t.val, by simpa using t.isLt⟩
      (by simpa using e))

private theorem layout_iff {i : Instance} {p : List ℕ} (h : Span p i.2.1.length) :
    Layout i p ↔ i.1 = 2 ∧ StagesWellFormed i.1 i.2.1 ∧
      UnitJobs i.2.1.length (i.2.2.1.map Prod.fst) ∧ 0 < i.2.2.1.length := by
  have he (r : ℕ) (Q : ℕ → Prop) (hr : r ∈ p) : (∀ k ∈ p, r = k → Q k) ↔ Q r :=
    ⟨fun a => a r hr rfl, fun a k _ e => e ▸ a⟩
  have hs (a b : List ℕ) : a.toFinset = b.toFinset ↔
      (∀ k ∈ a, k ∈ b) ∧ ∀ k ∈ b, k ∈ a := by
    simp only [Finset.ext_iff, List.mem_toFinset]; grind
  simp only [Layout, he _ _ (h.index le_rfl), loop_iff h, List.getD_eq_get, StagesWellFormed,
    nodupValues, hs, UnitJobs, List.forall_mem_map, List.length_pos_iff, and_imp]
  tauto

private theorem arcs_iff {i : Instance} {p : List ℕ} (h : Span p i.2.2.2.1.length) :
    Arcs i p ↔ (∀ e ∈ i.2.2.2.1, e.1 < i.2.2.1.length ∧ e.2 < i.2.2.1.length) ∧
      (i.2.2.2.1.map Prod.fst).Nodup ∧ (i.2.2.2.1.map Prod.snd).Nodup := by
  simp only [Arcs, loop_iff h, List.getD_eq_get, nodupValues, forall_and]

private abbrev Job (i : Instance) := Fin i.2.2.1.length
private abbrev Stage (i : Instance) := Fin i.2.1.length
private abbrev starts (i : Instance) (w : Sheet) := fun j : Job i => fun s : Stage i => slot w j s

private theorem conflicts_iff {i : Instance} {w : Sheet} (hj : Span w.1 i.2.2.1.length)
    (hs : Span w.1 i.2.1.length) :
    Conflicts i w ↔ IsMPTOpenShopSchedule i.2.1 (fun _ _ => 1) (starts i w) := by
  simp only [Conflicts, loop_iff hj, loop_iff hs, List.getD_eq_get, IsMPTOpenShopSchedule,
    Nat.Ico_succ_singleton, Finset.disjoint_singleton, starts, Fin.val_inj]
  constructor
  · intro h
    exact ⟨fun j s t ne e => ne ((h j s j t e).1 rfl), fun j s k t ne ⟨m, hm, hn⟩ e =>
      ne (Prod.ext ((h j s k t e).2 m hm hn).1 ((h j s k t e).2 m hm hn).2)⟩
  · rintro ⟨a, b⟩ j s k t e
    constructor
    · rintro rfl
      exact not_ne_iff.mp fun ne => a j s t ne e
    · intro m hm hn
      exact Prod.mk.inj (not_ne_iff.mp fun ne => b j s k t ne ⟨m, hm, hn⟩ e)

private def charge (i : Instance) (c : ℕ → ℕ) (j : ℕ) :=
  (i.2.2.1.getD j ([], 0)).2 * c j

private def spent (i : Instance) (c : ℕ → ℕ) (n : ℕ) := ∑ j ∈ Finset.range n, charge i c j

private theorem spent_eq (i : Instance) (c : ℕ → ℕ) :
    spent i c i.2.2.1.length = ∑ j : Job i, weight i j * c j := by
  rw [spent, ← Fin.sum_univ_eq_sum_range]
  simp only [charge, weight, List.getD_eq_get]

private theorem sound {i : Instance} {w : Sheet} (h : Valid i w) :
    WellFormed i ∧ MultiprocessorTaskOpenShopChainsWeightedCompletionFeasible i := by
  obtain ⟨hs, hj, ha, layout, arcs, conflict, ledger⟩ := h
  obtain ⟨hm, hst, hunit, hn⟩ := (layout_iff hs).mp layout
  obtain ⟨he, hf, ht⟩ := (arcs_iff ha).mp arcs
  have hd := hf.of_map
  simp only [Ledger, loop_iff hj, loop_iff hs] at ledger
  obtain ⟨hrow, hend, hprec⟩ := ledger
  let c (j : ℕ) := w.2.2.1.getD j 0
  have upper (j : Job i) : completionTime (fun _ _ => 1) (starts i w) j ≤ c j :=
    Finset.sup_le_iff.mpr fun s _ => (hrow j).1 s
  have strict {j k : ℕ} (e : (j, k) ∈ i.2.2.2.1) : c j < c k := by
    let s : Stage i := ⟨0, List.length_pos_iff.mpr hst.1⟩
    exact lt_of_le_of_lt (hprec _ e s) ((hrow ⟨k, (he _ e).2⟩).1 s)
  have path {j k : ℕ} (p : Relation.TransGen (fun a b => (a, b) ∈ i.2.2.2.1) j k) :
      c j < c k := by
    induction p with
    | single e => exact strict e
    | tail _ e ih => exact ih.trans (strict e)
  refine ⟨⟨⟨hm, hst, hunit, hd, he, (List.nodup_map_iff_inj_on hd).mp hf,
    (List.nodup_map_iff_inj_on hd).mp ht, fun j p => lt_irrefl _ (path p)⟩, hn⟩,
    starts i w, ⟨(conflicts_iff hj hs).mp conflict, fun j k e s =>
      (upper j).trans (hprec (j.val, k.val) e s)⟩, ?_⟩
  have budget (n : ℕ) (hn : n ≤ i.2.2.1.length) : spent i c n ≤ w.2.2.2.getD n 0 := by
    induction n with
    | zero => simp [spent]
    | succ n ih =>
      rw [spent, Finset.sum_range_succ]
      exact (Nat.add_le_add_right (ih (by omega)) _).trans (hrow ⟨n, hn⟩).2
  apply le_trans _ ((budget _ le_rfl).trans (hend _ (hj.index le_rfl) rfl))
  rw [spent_eq]
  exact Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (upper j)

-- Compress *all* starts, even those of weight-zero jobs and of empty machine sets.
private theorem ranked {i : Instance}
    (h : MultiprocessorTaskOpenShopChainsWeightedCompletionFeasible i) :
    ∃ σ : Job i → Stage i → ℕ, IsMPTOpenShopPrecedenceSchedule i.2.1 i.2.2.2.1 σ ∧
      (∑ j, weight i j * completionTime (fun _ _ => 1) σ j) ≤ i.2.2.2.2 ∧
      ∀ j s, σ j s ≤ i.2.2.1.length * i.2.1.length := by
  obtain ⟨σ, ⟨⟨job, shared⟩, prec⟩, cost⟩ := h
  let times := Finset.univ.image fun q : Job i × Stage i => σ q.1 q.2
  let rank (t : ℕ) := (times ∩ Finset.range t).card
  have earlier (t : ℕ) : rank t ≤ t :=
    (Finset.card_le_card Finset.inter_subset_right).trans_eq (Finset.card_range _)
  have order (j : Job i) (s : Stage i) {u : ℕ} (hu : σ j s < u) : rank (σ j s) < rank u := by
    apply Finset.card_lt_card
    refine ⟨Finset.inter_subset_inter (Finset.Subset.refl _) (Finset.range_mono hu.le), ?_⟩
    have ht : σ j s ∈ times := Finset.mem_image.mpr ⟨(j, s), Finset.mem_univ _, rfl⟩
    intro sub
    have := sub (Finset.mem_inter.mpr ⟨ht, Finset.mem_range.mpr hu⟩)
    simpa using (Finset.mem_inter.mp this).2
  let τ (j : Job i) (s : Stage i) := rank (σ j s)
  have sep (j : Job i) (s : Stage i) (k : Job i) (t : Stage i) (h : σ j s ≠ σ k t) :
      τ j s ≠ τ k t := by
    rcases lt_or_gt_of_ne h with hl | hg
    · exact (order j s hl).ne
    · exact (order k t hg).ne'
  simp only [Nat.Ico_succ_singleton, Finset.disjoint_singleton] at job shared
  refine ⟨τ, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [IsMPTOpenShopSchedule, Nat.Ico_succ_singleton, Finset.disjoint_singleton]
    exact ⟨fun j s t e => sep _ _ _ _ (job j s t e),
      fun j s k t e m => sep _ _ _ _ (shared j s k t e m)⟩
  · intro j k e t
    exact Finset.sup_le_iff.mpr fun s hs => order j s (Finset.sup_le_iff.mp (prec j k e t) s hs)
  · refine le_trans (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ ?_) cost
    exact Finset.sup_le_iff.mpr fun s hs =>
      (Nat.add_le_add_right (earlier (σ j s)) 1).trans (Finset.le_sup (f := fun t => σ j t + 1) hs)
  · intro j s
    apply le_trans (Finset.card_le_card Finset.inter_subset_left)
    exact Finset.card_image_le.trans (by simp [Job, Stage])

private abbrev finishes (i : Instance) (σ : Job i → Stage i → ℕ) :=
  List.ofFn (completionTime (fun _ _ => 1) σ)

private def record (L : ℕ) (i : Instance) (σ : Job i → Stage i → ℕ) : Sheet :=
  (List.range (L + 1), List.ofFn (fun j => List.ofFn (σ j)), finishes i σ,
    List.ofFn fun j : Fin (i.2.2.1.length + 1) => spent i (fun k => (finishes i σ).getD k 0) j)

private theorem readEntry {A : Type} {n : ℕ} (f : Fin n → A) (d : A) (j : Fin n) :
    (List.ofFn f).getD j d = f j := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem recorded {L : ℕ} {i : Instance} {σ : Job i → Stage i → ℕ}
    (hs : i.2.1.length ≤ L) (hj : i.2.2.1.length ≤ L) (ha : i.2.2.2.1.length ≤ L)
    (hw : WellFormed i) (hσ : IsMPTOpenShopPrecedenceSchedule i.2.1 i.2.2.2.1 σ)
    (cost : (∑ j, weight i j * completionTime (fun _ _ => 1) σ j) ≤ i.2.2.2.2) :
    Valid i (record L i σ) ∧
      spent i (fun k => (finishes i σ).getD k 0) i.2.2.1.length ≤ i.2.2.2.2 := by
  let w := record L i σ
  let c (j : ℕ) := (finishes i σ).getD j 0
  have paid : spent i c i.2.2.1.length ≤ i.2.2.2.2 := by
    simpa only [spent_eq, c, finishes, readEntry] using cost
  have cover (n : ℕ) (h : n ≤ L) : Span w.1 n := by
    simp only [Span, w, record, List.mem_range]
    exact ⟨by omega, fun j _ hj' => by omega⟩
  have beginAt (j : Job i) (s : Stage i) : slot w j s = σ j s := by
    simp only [slot, w, record, readEntry]
  have balance (j : ℕ) (h : j ≤ i.2.2.1.length) : w.2.2.2.getD j 0 = spent i c j :=
    readEntry (fun k : Fin (i.2.2.1.length + 1) => spent i c k) 0 ⟨j, by omega⟩
  obtain ⟨⟨hm, hst, hu, hd, he, hf, ht, _⟩, hn⟩ := hw
  refine ⟨⟨cover _ hs, cover _ hj, cover _ ha, (layout_iff (cover _ hs)).mpr ⟨hm, hst, hu, hn⟩,
    (arcs_iff (cover _ ha)).mpr ⟨he, hd.map_on hf, hd.map_on ht⟩,
    (conflicts_iff (cover _ hj) (cover _ hs)).mpr ?_, ?_⟩, paid⟩
  · rw [show starts i w = σ from funext fun j => funext (beginAt j)]
    exact hσ.1
  · change Ledger i w
    simp only [Ledger, loop_iff (cover _ hj), loop_iff (cover _ hs)]
    refine ⟨fun j => ⟨fun s => ?_, ?_⟩, fun n _ en => ?_, fun e he' s => ?_⟩
    · rw [beginAt]
      change σ j s < (finishes i σ).getD j 0
      rw [finishes, readEntry]
      exact Finset.le_sup (f := fun t => σ j t + 1) (Finset.mem_univ s)
    · rw [balance _ j.isLt.le, balance _ j.isLt, spent, spent, Finset.sum_range_succ]
      exact le_rfl
    · subst n
      rw [balance _ le_rfl]
      exact paid
    · let j : Job i := ⟨e.1, (he _ he').1⟩
      let k : Job i := ⟨e.2, (he _ he').2⟩
      change (finishes i σ).getD j 0 ≤ slot w k s
      rw [finishes, readEntry, beginAt]
      exact hσ.2 j k he' s

private theorem inputSize {x : List Bool} {i : Instance} (h : bitDecode x = some i) :
    i.2.1.length ≤ x.length ∧ i.2.2.1.length ≤ x.length ∧ i.2.2.2.1.length ≤ x.length ∧
      i.2.2.2.2.size ≤ x.length + 1 := by
  obtain ⟨m, a, rfl, _, ha⟩ := decoded_pair_parts h
  obtain ⟨s, b, rfl, hs, hb⟩ := decoded_pair_parts ha
  obtain ⟨j, d, rfl, hj, hd⟩ := decoded_pair_parts hb
  obtain ⟨e, k, rfl, he, hk⟩ := decoded_pair_parts hd
  have hS : i.2.1.length ≤ s.length := decoded_list_length_le hs
  have hJ : i.2.2.1.length ≤ j.length := decoded_list_length_le hj
  have hE : i.2.2.2.1.length ≤ e.length := decoded_list_length_le he
  have hK := Cslib.Complexity.FramedCNF.length_normalizeNat_le k
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, length_encodeNat,
    show decodeNat k = i.2.2.2.2 from Option.some.inj hk] at hK
  simp only [List.length_append, length_delimit]
  omega

open Polynomial in
private noncomputable def allowance : Polynomial ℕ :=
  let b := X * X + X + 2
  let c := b * (2 * b + 1)
  5 * c + 2 * (b * (2 * c + 1)) + 3

private theorem short {L : ℕ} {i : Instance} {σ : Job i → Stage i → ℕ}
    (hs : i.2.1.length ≤ L) (hj : i.2.2.1.length ≤ L) (hk : i.2.2.2.2.size ≤ L + 1)
    (small : ∀ j s, σ j s ≤ i.2.2.1.length * i.2.1.length)
    (paid : spent i (fun k => (finishes i σ).getD k 0) i.2.2.1.length ≤ i.2.2.2.2) :
    (bitEncode (record L i σ)).length ≤ allowance.eval L := by
  let b := L * L + L + 2
  let c := b * (2 * b + 1)
  have hL : L + 1 ≤ b := by unfold b; omega
  have hnr : i.2.2.1.length * i.2.1.length + 1 < b := by
    have := Nat.mul_le_mul hj hs
    unfold b
    omega
  have hp : (bitEncode (List.range (L + 1))).length ≤ c :=
    bounded_nat_list_encode_length_le _ b (by simpa using hL)
      fun _ e => (List.mem_range.mp e).trans_le hL
  have hm : (bitEncode (List.ofFn fun j => List.ofFn (σ j))).length ≤ b * (2 * c + 1) := by
    refine (length_bitEncode_list_le (m := c) ?_).trans (Nat.mul_le_mul_right _ (by simp; omega))
    intro row e
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp e
    refine bounded_nat_list_encode_length_le _ b (by simp; omega) ?_
    intro t ht
    obtain ⟨s, rfl⟩ := List.mem_ofFn.mp ht
    exact lt_trans (Nat.lt_succ_of_le (small j s)) hnr
  have hc : (bitEncode (finishes i σ)).length ≤ c := by
    refine bounded_nat_list_encode_length_le _ b (by simp [finishes]; omega) ?_
    intro t ht
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
    exact lt_of_le_of_lt (Finset.sup_le_iff.mpr fun s _ => Nat.succ_le_succ (small j s)) hnr
  let totals := List.ofFn fun j : Fin (i.2.2.1.length + 1) =>
    spent i (fun k => (finishes i σ).getD k 0) j
  have ht : (bitEncode totals).length ≤ c := by
    refine (list_nat_encode_length_le totals b ?_).trans
      (Nat.mul_le_mul_right _ (by simp [totals]; omega))
    intro t e
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp e
    exact (Nat.size_le_size ((Finset.sum_le_sum_of_subset
      (Finset.range_mono (Nat.le_of_lt_succ j.isLt))).trans paid)).trans (hk.trans hL)
  have eval : allowance.eval L = 5 * c + 2 * (b * (2 * c + 1)) + 3 := by
    simp [allowance, b, c]
  rw [eval]
  dsimp only [totals] at ht
  simp only [record, length_bitEncode_prod]
  omega

/-- **`OMPT2|chains; p_ij = 1|Σw_iC_i` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multiprocessorTaskOpenShopChainsWeightedCompletion_mem_NP :
    multiprocessorTaskOpenShopChainsWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  have di : PolyDecodable Instance := by
    repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  have dw : PolyDecodable Sheet := by
    repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  refine DecodedInputTests.mem_NP_of_checks (check := Valid)
    (good := fun i => WellFormed i ∧ MultiprocessorTaskOpenShopChainsWeightedCompletionFeasible i)
    di dw allowance (fun x => ?_) compiled (fun _ _ h => sound h) ?_
  · cases hx : bitDecode (α := Instance) x <;>
      simp [multiprocessorTaskOpenShopChainsWeightedCompletionDec, hx]
  · rintro x i hx ⟨well, feasible⟩
    obtain ⟨σ, hσ, hcost, small⟩ := ranked feasible
    obtain ⟨hs, hj, ha, hk⟩ := inputSize hx
    obtain ⟨ok, paid⟩ := recorded hs hj ha well hσ hcost
    exact ⟨_, ok, short hs hj hk small paid⟩

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsWeightedCompletion
