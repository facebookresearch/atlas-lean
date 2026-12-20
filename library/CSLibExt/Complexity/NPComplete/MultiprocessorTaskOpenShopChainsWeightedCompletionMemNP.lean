/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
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

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory BinaryNatEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw polyConst)
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open MultiprocessorTaskOpenShopPrecedenceMakespan
  (IsMPTOpenShopSchedule IsMPTOpenShopPrecedenceSchedule)
open UnitFlowShopPrecedenceMakespan (UnitJobs)

private abbrev Instance :=
  MultiprocessorTaskOpenShopChainsTardiness.MultiprocessorTaskOpenShopChainsTardinessInstance

-- Indices, a job-by-stage start matrix, completion bounds, and cumulative cost bounds.
-- Missing numeric entries denote zero; all checks use the same total lookups.
private abbrev Sheet := List ℕ × List (List ℕ) × List ℕ × List ℕ
private abbrev Word := List Bool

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
section Circuit

variable {X A B : Type} [BitstringEncoding X] [BitstringEncoding A] [BitstringEncoding B]

private def Wire (f : X → A) : Prop :=
  ∃ g : Word → Word, IsPolyTime g ∧ ∀ u x, bitDecode u = some x → bitDecode (g u) = some (f x)

private def Gate (P : X → Prop) : Prop :=
  ∃ g : Word → Bool, IsPolyTime g ∧ ∀ u x, bitDecode u = some x → (g u = true ↔ P x)

private theorem inputWire : Wire (fun x : X => x) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

private theorem fixedWire (k : ℕ) : Wire (fun _ : X => k) :=
  ⟨_, polyConst (bitEncode k), fun _ _ _ => bitDecode_bitEncode k⟩

private theorem splitWire {f : X → A × B} (h : Wire f) :
    Wire (fun x => (f x).1) ∧ Wire (fun x => (f x).2) := by
  obtain ⟨g, hg, e⟩ := h
  exact ⟨⟨_, hg.comp polyFirstFrame, fun u x hu => (decode_pair_fields (e u x hu)).1⟩,
    ⟨_, hg.comp polyAfterFrame, fun u x hu => (decode_pair_fields (e u x hu)).2⟩⟩

private theorem leftWire {f : X → A × B} (h : Wire f) : Wire (fun x => (f x).1) :=
  (splitWire h).1

private theorem rightWire {f : X → A × B} (h : Wire f) : Wire (fun x => (f x).2) :=
  (splitWire h).2

private theorem natWire {f : X → ℕ} (h : Wire f) :
    ∃ v : Word → Word, IsPolyTime v ∧ ∀ u x, bitDecode u = some x → decodeNat (v u) = f x := by
  obtain ⟨v, hv, e⟩ := h
  exact ⟨v, hv, fun u x hu => Option.some.inj (e u x hu)⟩

variable {a b : X → ℕ} {l : X → List A} {P Q : X → Prop}

private theorem lookupWire {d : A} (hl : Wire l) (ha : Wire a) :
    Wire (fun x => (l x).getD (a x) d) := by
  obtain ⟨r, hr, er⟩ := hl
  obtain ⟨j, hj, ej⟩ := natWire ha
  refine ⟨_, polyIte (polyFrameLt hj hr) (polyFrameAt hj hr) (polyConst (bitEncode d)), ?_⟩
  intro u x hu
  have hd := er u x hu
  dsimp only
  simp only [frameLt_decode hd, ← ej u x hu, decide_eq_true_eq]
  split
  · next h => rw [List.getD_eq_getElem _ _ h]; exact frameAt_decode hd h
  · next h => rw [List.getD_eq_default _ _ (le_of_not_gt h), bitDecode_bitEncode]

private theorem arithmetic (op : ℕ → ℕ → ℕ)
    (h : ∀ {r s : Word → Word}, IsPolyTime r → IsPolyTime s →
      IsPolyTime fun u => encodeNat (op (decodeNat (r u)) (decodeNat (s u))))
    (ha : Wire a) (hb : Wire b) : Wire (fun x => op (a x) (b x)) := by
  obtain ⟨r, hr, er⟩ := natWire ha
  obtain ⟨s, hs, es⟩ := natWire hb
  refine ⟨_, h hr hs, fun u x hu => ?_⟩
  rw [er u x hu, es u x hu]
  exact bitDecode_bitEncode _

private theorem compareGate (R : ℕ → ℕ → Prop) [DecidableRel R]
    (h : ∀ {r s : Word → Word}, IsPolyTime r → IsPolyTime s →
      IsPolyTime fun u => decide (R (decodeNat (r u)) (decodeNat (s u))))
    (ha : Wire a) (hb : Wire b) : Gate (fun x => R (a x) (b x)) := by
  obtain ⟨r, hr, er⟩ := natWire ha
  obtain ⟨s, hs, es⟩ := natWire hb
  refine ⟨_, h hr hs, fun u x hu => ?_⟩
  rw [decide_eq_true_eq, er u x hu, es u x hu]

private theorem belowGate (ha : Wire a) (hl : Wire l) : Gate (fun x => a x < (l x).length) := by
  obtain ⟨r, hr, er⟩ := hl
  obtain ⟨s, hs, es⟩ := natWire ha
  exact ⟨_, polyFrameLt hs hr, fun u x hu => by
    rw [frameLt_decode (er u x hu), es u x hu, decide_eq_true_eq]⟩

private theorem countGate (hl : Wire l) (ha : Wire a) : Gate (fun x => (l x).length = a x) := by
  obtain ⟨r, hr, er⟩ := hl
  obtain ⟨s, hs, es⟩ := natWire ha
  exact ⟨_, polyFrameCountEq hs hr, fun u x hu => by
    rw [frameCountEq_decode (er u x hu), es u x hu, decide_eq_true_eq]⟩

private theorem bothGate (hp : Gate P) (hq : Gate Q) : Gate (fun x => P x ∧ Q x) := by
  obtain ⟨r, hr, er⟩ := hp
  obtain ⟨s, hs, es⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.and hr hs, fun u x hu => by
    rw [Bool.and_eq_true, er u x hu, es u x hu]⟩

private theorem ifGate (hp : Gate P) (hq : Gate Q) : Gate (fun x => P x → Q x) := by
  obtain ⟨r, hr, er⟩ := hp
  obtain ⟨s, hs, es⟩ := hq
  exact ⟨_, IsPolyTime.combine (fun c d => !c || d) hr hs, fun u x hu => by
    dsimp only
    rw [← er u x hu, ← es u x hu]; cases r u <;> simp⟩

private theorem allGate {R : X → A → Prop} (hl : Wire l)
    (hR : Gate (fun z : X × A => R z.1 z.2)) : Gate (fun x => ∀ y ∈ l x, R x y) := by
  classical
  obtain ⟨r, hr, er⟩ := hl
  obtain ⟨s, hs, es⟩ := hR
  have hi : IsPolyTime (id : Word → Word) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAllF (P := fun u v => s (delimit u ++ v))
    ((polyPack polyFirstFrame polyAfterFrame).comp hs) hi hr, fun u x hu => ?_⟩
  rw [allF_decode (er u x hu) (Q := fun y => decide (R x y)) ?_, List.all_eq_true]
  · simp
  intro v y hv
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  apply es _ (x, y)
  rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq]
  simp [hu, hv]

private theorem memberGate {xs : X → List ℕ} (ha : Wire a) (hx : Wire xs) :
    Gate (fun x => a x ∈ xs x) := by
  obtain ⟨r, hr, er⟩ := hx
  obtain ⟨s, hs, es⟩ := natWire ha
  refine ⟨_, polyAnyF (P := fun u v => decide (decodeNat u = decodeNat v))
    (polyNatEq polyFirstFrame polyAfterFrame) hs hr, fun u x hu => ?_⟩
  rw [anyF_decode (er u x hu) (Q := fun k => decide (a x = k)) ?_, List.any_eq_true]
  · simp
  intro v y hv
  rw [es u x hu, show decodeNat v = y from Option.some.inj hv]

private theorem leGate (ha : Wire a) (hb : Wire b) : Gate (fun x => a x ≤ b x) := by
  obtain ⟨r, hr, er⟩ := compareGate (· < ·) polyNatLt hb ha
  refine ⟨_, polyNotB hr, fun u x hu => ?_⟩
  dsimp only at er ⊢
  rw [← not_lt, ← er u x hu]
  simp

end Circuit

private theorem compiled : Gate (fun q : Instance × Sheet => Valid q.1 q.2) := by
  unfold Valid Span Layout Arcs Conflicts Ledger Loop slot
  repeat' first
    | apply bothGate
    | apply ifGate
    | apply allGate
    | apply memberGate
    | apply countGate
    | apply belowGate
    | apply compareGate (· < ·) polyNatLt
    | apply leGate
    | apply compareGate (· = ·) polyNatEq
    | apply arithmetic (· + ·) polyEncodeAdd
    | apply arithmetic (· * ·) polyEncodeMul
    | apply lookupWire
    | exact inputWire
    | apply fixedWire
    | apply leftWire
    | apply rightWire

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

private theorem inputSize {x : Word} {i : Instance} (h : bitDecode x = some i) :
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

private theorem matrixBound (M : List (List ℕ)) (b : ℕ)
    (h : ∀ row ∈ M, (bitEncode row).length ≤ b) :
    (bitEncode M).length ≤ M.length * (2 * b + 1) := by
  induction M with
  | nil => exact Nat.zero_le _
  | cons row rs ih =>
    have hr := h row (by simp)
    have ht := ih fun r e => h r (List.mem_cons_of_mem _ e)
    change (delimit (bitEncode row) ++ bitEncode rs).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.succ_mul rs.length]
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
    refine (matrixBound _ c ?_).trans (Nat.mul_le_mul_right _ (by simp; omega))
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
  change (delimit (bitEncode (List.range (L + 1))) ++
    (delimit (bitEncode (List.ofFn fun j => List.ofFn (σ j))) ++
    (delimit (bitEncode (finishes i σ)) ++ bitEncode totals))).length ≤ _
  simp only [List.length_append, length_delimit]
  omega

private def verify (g : Word → Bool) (q : Word × Word) : Bool :=
  (bitDecode (α := Instance) q.1).isSome && (bitDecode (α := Sheet) q.2).isSome &&
    g (delimit q.1 ++ q.2)

private theorem fast {g : Word → Bool} (hg : IsPolyTime g) : IsPolyTime (verify g) := by
  have di : PolyDecodable Instance := by
    repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  have dw : PolyDecodable Sheet := by
    repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  have raw : IsPolyTime unframeBits := polyBlocks [] (fun b => [b]) (fun _ => [])
  have x := polyFirstFrame.comp raw
  have w := polyAfterFrame.comp raw
  refine polyFromRaw (IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and (di _ x) (dw _ w))
    ((polyPack x w).comp hg)) ?_
  intro q
  change verify g (unframeBits (firstFrame (delimit (bitEncode q.1) ++ bitEncode q.2)),
    unframeBits (afterFrame (delimit (bitEncode q.1) ++ bitEncode q.2))) = verify g q
  simp [unframeBits_encode]

/-- **`OMPT2|chains; p_ij = 1|Σw_iC_i` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multiprocessorTaskOpenShopChainsWeightedCompletion_mem_NP :
    multiprocessorTaskOpenShopChainsWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨g, hg, spec⟩ := compiled
  refine ⟨allowance, verify g, fast hg, fun x => ?_⟩
  unfold multiprocessorTaskOpenShopChainsWeightedCompletionDec
  cases hx : bitDecode (α := Instance) x with
  | none => simp [verify, hx]
  | some i =>
    have correct (w : Word) (s : Sheet) (hw : bitDecode w = some s) :
        verify g (x, w) = true ↔ Valid i s := by
      simp only [verify, hx, hw, Option.isSome_some, Bool.true_and]
      apply spec _ (i, s)
      rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq]
      simp [hx, hw]
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨well, feasible⟩
      obtain ⟨σ, hσ, hcost, small⟩ := ranked feasible
      obtain ⟨hs, hj, ha, hk⟩ := inputSize hx
      obtain ⟨ok, paid⟩ := recorded hs hj ha well hσ hcost
      exact ⟨_, short hs hj hk small paid, (correct _ _ (bitDecode_bitEncode _)).mpr ok⟩
    · rintro ⟨w, _, hw⟩
      cases hs : bitDecode (α := Sheet) w with
      | none => simp [verify, hs] at hw
      | some s => exact sound ((correct w s hs).mp hw)

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsWeightedCompletion
