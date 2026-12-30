/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesChainsMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.GetD

/-!
# NP membership for `OMPM2|chains|C_max`

A certificate gives a machine, start and finish for each operation, a topological rank for
each job and a list of indices. The list covers the job, stage and arc indices: we check that
it contains the three lengths and is closed under predecessor. This lets the verifier compare
positions even when two input rows are identical. It compares machine sets extensionally and
checks acyclicity independently of the times, since processing times can vanish.

The decoded tests read the original payloads, not just canonical encodings. They check
finishes by binary addition; no scan runs for a binary time bound.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesChainsMakespan

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod)
open Cslib.Complexity.FramedCNF (length_normalizeNat_le normalizeNat_eq_encode_decode)
open MultipurposeFlowShopThreeJobs (Job Stage processingTime)
open MultipurposeFlowShopPrecedenceMakespan (Prec completionTime)

private abbrev Input := MultipurposeOpenShopTwoMachinesChainsMakespanInstance

/-! ### The schedule and well-formedness tests -/

/-- Machine, start, finish. -/
private abbrev Slot := ℕ × ℕ × ℕ
private abbrev Table := List (List Slot)
private abbrev Cert := List ℕ × List ℕ × Table

private def slot (t : Table) (j s : ℕ) : Slot := (t.getD j []).getD s (0, 0, 0)

private def closed (l : List ℕ) : Prop := ∀ k ∈ l, k = 0 ∨ ∃ j ∈ l, j + 1 = k

private def covers {α : Type} (l : List ℕ) (a : List α) : Prop := ∃ k ∈ l, a.length = k

private def each {α : Type} (l : List ℕ) (a : List α) (p : ℕ → Prop) : Prop :=
  ∀ k ∈ l, k < a.length → p k

private def stagesOk (l : List ℕ) (ms jobs : List (List ℕ)) : Prop :=
  0 < ms.length ∧ (∀ m ∈ ms, ∀ k ∈ m, k < 2) ∧
    (each l ms fun s => each l ms fun t =>
      (ms.getD s []).toFinset = (ms.getD t []).toFinset → s = t) ∧
    (∀ m ∈ ms, 0 < m.length) ∧
    ∀ row ∈ jobs, ∃ k ∈ l, ms.length = k ∧ row.length = k

private def arcsOk (l rank : List ℕ) (jobs : List (List ℕ)) (arcs : List (ℕ × ℕ)) : Prop :=
  (∀ a ∈ arcs, a.1 < jobs.length ∧ a.2 < jobs.length ∧ rank.getD a.1 0 < rank.getD a.2 0) ∧
    each l arcs fun u => each l arcs fun v =>
      let a := arcs.getD u (0, 0)
      let b := arcs.getD v (0, 0)
      a.1 = b.1 ∨ a.2 = b.2 → u = v

private def apart (a b : Slot) : Prop :=
  a.2.1 = a.2.2 ∨ b.2.1 = b.2.2 ∨ a.2.2 ≤ b.2.1 ∨ b.2.2 ≤ a.2.1

private def pairOk (arcs : List (ℕ × ℕ)) (j s k u : ℕ) (a b : Slot) : Prop :=
  ((j = k ∨ a.1 = b.1) → (j = k ∧ s = u) ∨ apart a b) ∧
    ((j, k) ∈ arcs → a.2.2 ≤ b.2.1)

private def scheduleOk (i : Input) (l : List ℕ) (t : Table) : Prop :=
  each l i.1.2.2.1 fun j => each l i.1.2.1 fun s =>
    let a := slot t j s
    a.1 ∈ i.1.2.1.getD s [] ∧ a.2.1 + (i.1.2.2.1.getD j []).getD s 0 = a.2.2 ∧
      a.2.2 ≤ i.1.2.2.2 ∧
      each l i.1.2.2.1 fun k => each l i.1.2.1 fun u => pairOk i.2 j s k u a (slot t k u)

private def accepts (i : Input) (c : Cert) : Prop :=
  closed c.1 ∧ covers c.1 i.1.2.1 ∧ covers c.1 i.1.2.2.1 ∧ covers c.1 i.2 ∧ i.1.1 = 2 ∧
    stagesOk c.1 i.1.2.1 i.1.2.2.1 ∧ arcsOk c.1 c.2.1 i.1.2.2.1 i.2 ∧ scheduleOk i c.1 c.2.2

private theorem testAccepts : Test (fun x : Input × Cert => accepts x.1 x.2) := by
  simp only [accepts, closed, covers, stagesOk, arcsOk, scheduleOk, each, pairOk, apart, slot,
    Finset.Subset.antisymm_iff, Finset.subset_iff, List.mem_toFinset]
  repeat' first
    | apply Test.and | apply Test.or | apply Test.all | apply Test.ex | apply Test.imp
    | apply Test.lt | apply Test.le | apply Test.eq | apply Test.mem
    | apply DecodedInputTests.Checks.edge
    | exact Readable.input | apply Readable.fst | apply Readable.snd | apply Readable.get
    | apply Readable.len | apply Readable.add | exact Readable.const _

/-! ### Recovering a schedule -/

private theorem each_iff {α : Type} {l : List ℕ} {a : List α} (hl : closed l)
    (ha : covers l a) (p : ℕ → Prop) : each l a p ↔ ∀ k : Fin a.length, p k := by
  obtain ⟨n, hn, he⟩ := ha
  have down (j : ℕ) (hj : j ≤ n) : j ∈ l := by
    induction hj using Nat.decreasingInduction with
    | self => exact hn
    | of_succ j _ ih =>
      obtain h | ⟨k, hk, e⟩ := hl _ ih
      · omega
      · rwa [show j = k by omega]
  exact ⟨fun h k => h k (down k (he ▸ k.isLt.le)) k.isLt, fun h k _ hk => h ⟨k, hk⟩⟩

private theorem stages_iff {i : Input} {l : List ℕ} (hl : closed l) (hm : covers l i.1.2.1)
    (h₂ : i.1.1 = 2) :
    stagesOk l i.1.2.1 i.1.2.2.1 ↔ MultipurposeOpenShopMakespan.WellFormed i.1 := by
  simp only [stagesOk, each_iff hl hm, List.getD_eq_get, MultipurposeOpenShopMakespan.WellFormed,
    MultipurposeFlowShopPrecedenceMakespan.StagesWellFormed, h₂, List.length_pos_iff_ne_nil,
    List.nodup_iff_injective_getElem, Function.Injective, List.getElem_map,
    List.get_eq_getElem, Fin.val_inj]
  obtain ⟨k, hk, he⟩ := hm
  constructor
  · rintro ⟨h, b, d, m, j⟩
    refine ⟨⟨h, b, ?_⟩, m, fun r hr => ?_⟩
    · intro s t est
      have e := d ⟨s, by simpa using s.isLt⟩ ⟨t, by simpa using t.isLt⟩ est
      have ev := congrArg Fin.val e
      exact Fin.ext ev
    obtain ⟨_, _, e, f⟩ := j r hr
    exact f.trans e.symm
  · rintro ⟨⟨h, b, d⟩, m, j⟩
    refine ⟨h, b, ?_, m, fun r hr => ⟨k, hk, he, (j r hr).trans he⟩⟩
    intro s t est
    have e := @d ⟨s, by simp⟩ ⟨t, by simp⟩ est
    have ev := congrArg Fin.val e
    exact Fin.ext ev

private theorem arcs_iff {l rank : List ℕ} {jobs : List (List ℕ)} {arcs : List (ℕ × ℕ)}
    (hl : closed l) (ha : covers l arcs) : arcsOk l rank jobs arcs ↔
      F3UnitChainsLateJobs.ChainsWellFormed jobs.length arcs ∧
        ∀ a ∈ arcs, rank.getD a.1 0 < rank.getD a.2 0 := by
  simp only [arcsOk, each_iff hl ha, List.getD_eq_get, Fin.val_inj]
  constructor
  · rintro ⟨h, hu⟩
    have uniq : ∀ a ∈ arcs, ∀ b ∈ arcs, a.1 = b.1 ∨ a.2 = b.2 → a = b := by
      intro a ha b hb hab
      obtain ⟨u, rfl⟩ := List.mem_iff_get.mp ha
      obtain ⟨v, rfl⟩ := List.mem_iff_get.mp hb
      exact congrArg arcs.get (hu u v hab)
    have inc {a b : ℕ} (hab : Relation.TransGen (fun j k => (j, k) ∈ arcs) a b) :
        rank.getD a 0 < rank.getD b 0 := by
      induction hab with
      | single he => exact (h _ he).2.2
      | tail _ he ih => exact ih.trans (h _ he).2.2
    exact ⟨⟨List.nodup_iff_injective_get.mpr (fun {u v} e => hu u v (.inl (congrArg Prod.fst e))),
      fun a ha => ⟨(h a ha).1, (h a ha).2.1⟩, fun a ha b hb e => uniq a ha b hb (.inl e),
      fun a ha b hb e => uniq a ha b hb (.inr e), fun j hj => (lt_irrefl _ (inc hj))⟩,
      fun a ha => (h a ha).2.2⟩
  · rintro ⟨⟨hd, hb, hs, ht, -⟩, hr⟩
    refine ⟨fun a ha => ⟨(hb a ha).1, (hb a ha).2, hr a ha⟩, fun u v h => hd.injective_get ?_⟩
    exact h.elim (hs _ (List.get_mem _ u) _ (List.get_mem _ v))
      (ht _ (List.get_mem _ u) _ (List.get_mem _ v))

private theorem apart_iff (a b : Slot) (ha : a.2.1 ≤ a.2.2) (hb : b.2.1 ≤ b.2.2) :
    apart a b ↔ Disjoint (Finset.Ico a.2.1 a.2.2) (Finset.Ico b.2.1 b.2.2) := by
  simp only [apart, Finset.disjoint_left, Finset.mem_Ico]
  constructor
  · intro _ _ _ _
    omega
  · intro h
    have := @h (max a.2.1 b.2.1)
    omega

private theorem schedule_iff {i : Input} {l : List ℕ} {t : Table} (hl : closed l)
    (hm : covers l i.1.2.1) (hj : covers l i.1.2.2.1) : scheduleOk i l t ↔
      ∀ (j : Job i.1) (s : Stage i.1),
        (slot t j s).1 ∈ i.1.2.1.get s ∧
        (slot t j s).2.1 + processingTime i.1 j s = (slot t j s).2.2 ∧
        (slot t j s).2.2 ≤ i.1.2.2.2 ∧
        ∀ (k : Job i.1) (u : Stage i.1), pairOk i.2 j s k u (slot t j s) (slot t k u) := by
  simp only [scheduleOk, each_iff hl hm, each_iff hl hj, List.getD_eq_get, processingTime]

private theorem sound {i : Input} {c : Cert} (h : accepts i c) :
    WellFormed i ∧ MultipurposeOpenShopTwoMachinesChainsMakespanFeasible i := by
  obtain ⟨hl, hm, hj, ha, h₂, hms, harcs, hs⟩ := h
  have hw := (stages_iff hl hm h₂).mp hms
  have ht := (schedule_iff hl hm hj).mp hs
  let σ (j : Job i.1) (s : Stage i.1) := (slot c.2.2 j s).2.1
  let a (j : Job i.1) (s : Stage i.1) : Fin i.1.1 :=
    ⟨(slot c.2.2 j s).1, hw.1.2.1 _ (List.get_mem _ s) _ (ht j s).1⟩
  have sep (j : Job i.1) (s : Stage i.1) (k : Job i.1) (u : Stage i.1)
      (hne : (j, s) ≠ (k, u)) (hc : j = k ∨ a j s = a k u) :
      Disjoint (Finset.Ico (σ j s) (σ j s + processingTime i.1 j s))
        (Finset.Ico (σ k u) (σ k u + processingTime i.1 k u)) := by
    have hp := ((ht j s).2.2.2 k u).1 (hc.imp (congrArg Fin.val) (congrArg Fin.val))
    have hd := hp.resolve_left fun e => hne (Prod.ext (Fin.ext e.1) (Fin.ext e.2))
    dsimp [σ]
    rw [(ht j s).2.1, (ht k u).2.1]
    exact (apart_iff _ _ ((ht j s).2.1 ▸ Nat.le_add_right _ _)
      ((ht k u).2.1 ▸ Nat.le_add_right _ _)).mp hd
  refine ⟨⟨hw, h₂, ((arcs_iff hl ha).mp harcs).1⟩, σ, a,
    ⟨fun j s => (ht j s).1, fun j s u hsu => sep j s j u
      (fun e => hsu (congrArg Prod.snd e)) (.inl rfl),
      fun j s k u hne he => sep j s k u hne (.inr he)⟩, ?_, ?_⟩
  · intro j k hprec u
    exact Finset.sup_le fun s _ => (ht j s).2.1.le.trans (((ht j s).2.2.2 k u).2 hprec)
  · intro j
    exact Finset.sup_le fun s _ => (ht j s).2.1.le.trans (ht j s).2.2.1

/-! ### Constructing a short certificate -/

/-- Counting strict ancestors supplies ranks even for chains of zero-duration jobs. -/
private theorem ranks {n : ℕ} {arcs : List (ℕ × ℕ)}
    (h : F3UnitChainsLateJobs.ChainsWellFormed n arcs) :
    ∃ r : List ℕ, r.length = n ∧ (∀ k ∈ r, k ≤ n) ∧
      ∀ a ∈ arcs, r.getD a.1 0 < r.getD a.2 0 := by
  classical
  let R := Relation.TransGen (fun j k => (j, k) ∈ arcs)
  let pred (k : ℕ) := (Finset.range n).filter fun j => R j k
  refine ⟨List.ofFn fun k : Fin n => (pred k).card, List.length_ofFn, ?_, ?_⟩
  · rw [List.forall_mem_ofFn_iff]
    intro k
    simpa using Finset.card_le_card (Finset.filter_subset (fun j => R j k) (Finset.range n))
  · rintro ⟨j, k⟩ he
    obtain ⟨hj, hk⟩ := h.2.1 _ he
    simp only at hj hk ⊢
    suffices (pred j).card < (pred k).card by simpa [List.getD, hj, hk] using this
    apply Finset.card_lt_card
    refine ⟨fun x hx => ?_, fun hsub => ?_⟩
    · obtain ⟨hx, hxj⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx, Relation.TransGen.tail hxj he⟩
    · have hmem : j ∈ pred k := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hj, Relation.TransGen.single he⟩
      exact h.2.2.2.2 j (Finset.mem_filter.mp (hsub hmem)).2

private def work (i : Input) : ℕ :=
  ∑ q : Job i.1 × Stage i.1, processingTime i.1 q.1 q.2

/-- Delete globally idle ticks. The clock can pause outside an operation, but advances
by precisely its processing time between its endpoints. -/
private theorem compress (i : Input) (σ : Job i.1 → Stage i.1 → ℕ) :
    ∃ f : ℕ → ℕ, Monotone f ∧ (∀ n, f n ≤ min n (work i)) ∧
      ∀ j s, f (σ j s) + processingTime i.1 j s = f (σ j s + processingTime i.1 j s) := by
  let span (q : Job i.1 × Stage i.1) :=
    Finset.Ico (σ q.1 q.2) (σ q.1 q.2 + processingTime i.1 q.1 q.2)
  let busy := Finset.univ.biUnion span
  let past (n : ℕ) := busy.filter (· < n)
  refine ⟨fun n => (past n).card, fun m n h => Finset.card_le_card ?_, fun n => le_min ?_ ?_, ?_⟩
  · intro x hx
    obtain ⟨hb, hm⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hb, hm.trans_le h⟩
  · exact (Finset.card_le_card (show past n ⊆ Finset.range n from fun _ hx =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)).trans_eq (Finset.card_range n)
  · refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
    simpa [span, work] using (Finset.card_biUnion_le (s := Finset.univ) (t := span))
  · intro j s
    have he : past (σ j s + processingTime i.1 j s) = past (σ j s) ∪ span (j, s) := by
      ext x
      simp only [past, Finset.mem_filter, Finset.mem_union, span, Finset.mem_Ico]
      have h : σ j s ≤ x ∧ x < σ j s + processingTime i.1 j s → x ∈ busy := fun hx =>
        Finset.mem_biUnion.mpr ⟨(j, s), Finset.mem_univ _, Finset.mem_Ico.mpr hx⟩
      grind
    have hd : Disjoint (past (σ j s)) (span (j, s)) := by
      exact Finset.disjoint_left.mpr fun _ hx hy =>
        (Finset.mem_filter.mp hx).2.not_ge (Finset.mem_Ico.mp hy).1
    simp [he, Finset.card_union_of_disjoint hd, span]

private def small (i : Input) (n : ℕ) (c : Cert) : Prop :=
  (c.1.length ≤ n ∧ ∀ k ∈ c.1, k < n) ∧ (c.2.1.length ≤ n ∧ ∀ k ∈ c.2.1, k < n) ∧
    c.2.2.length ≤ n ∧ ∀ row ∈ c.2.2, row.length ≤ n ∧ ∀ a ∈ row,
      a.1 < 2 ∧ a.2.1 ≤ a.2.2 ∧ a.2.2 ≤ min i.1.2.2.2 (work i)

private theorem complete {i : Input} {n : ℕ} (hm : i.1.2.1.length < n) (hj : i.1.2.2.1.length < n)
    (ha : i.2.length < n) (hw : WellFormed i)
    (hf : MultipurposeOpenShopTwoMachinesChainsMakespanFeasible i) :
    ∃ c, accepts i c ∧ small i n c := by
  obtain ⟨σ, a, ⟨helig, hjob, hmach⟩, hprec, hK⟩ := hf
  obtain ⟨r, hr, hb, hi⟩ := ranks hw.2.2
  obtain ⟨f, hmono, hbound, hstep⟩ := compress i σ
  let entry (j : Job i.1) (s : Stage i.1) : Slot :=
    (a j s, f (σ j s), f (σ j s + processingTime i.1 j s))
  let t := List.ofFn fun j => List.ofFn (entry j)
  have get (j : Job i.1) (s : Stage i.1) : slot t j s = entry j s := by
    simp [slot, t, List.getD]
  have end_le (j : Job i.1) (s : Stage i.1) :
      σ j s + processingTime i.1 j s ≤ completionTime (processingTime i.1) σ j :=
    Finset.le_sup (f := fun u => σ j u + processingTime i.1 j u) (Finset.mem_univ s)
  have finish (j : Job i.1) (s : Stage i.1) : (entry j s).2.2 ≤ min i.1.2.2.2 (work i) :=
    (hbound _).trans (min_le_min ((end_le j s).trans (hK j)) le_rfl)
  have hl : closed (List.range n) := by
    intro k hk
    rw [List.mem_range] at hk
    cases k with
    | zero => exact .inl rfl
    | succ m => exact .inr ⟨m, List.mem_range.mpr (by omega), rfl⟩
  have cm : covers (List.range n) i.1.2.1 := ⟨_, List.mem_range.mpr hm, rfl⟩
  have cj : covers (List.range n) i.1.2.2.1 := ⟨_, List.mem_range.mpr hj, rfl⟩
  have ca : covers (List.range n) i.2 := ⟨_, List.mem_range.mpr ha, rfl⟩
  refine ⟨(List.range n, r, t), ⟨hl, cm, cj, ca, hw.2.1, (stages_iff hl cm hw.2.1).mpr hw.1,
    (arcs_iff hl ca).mpr ⟨hw.2.2, hi⟩, (schedule_iff hl cm cj).mpr ?_⟩, ?_⟩
  · intro j s
    simp only [get]
    refine ⟨helig j s, hstep j s, (le_min_iff.mp (finish j s)).1, fun k u => ⟨?_, ?_⟩⟩
    · intro hc
      by_cases e : (j, s) = (k, u)
      · exact .inl ⟨congrArg (fun q => q.1.val) e, congrArg (fun q => q.2.val) e⟩
      have hd : Disjoint (Finset.Ico (σ j s) (σ j s + processingTime i.1 j s))
          (Finset.Ico (σ k u) (σ k u + processingTime i.1 k u)) := by
        rcases hc with h | h
        · have := Fin.ext h
          subst k
          exact hjob j s u fun hsu => e (by rw [hsu])
        · exact hmach j s k u e (Fin.ext h)
      have sep := (apart_iff (0, σ j s, σ j s + processingTime i.1 j s)
        (0, σ k u, σ k u + processingTime i.1 k u) (Nat.le_add_right _ _)
        (Nat.le_add_right _ _)).mpr hd
      right
      exact sep.imp (congrArg f) (fun h => h.imp (congrArg f)
        (fun e => e.imp (fun h => hmono h) (fun h => hmono h)))
    · exact fun h => hmono ((end_le j s).trans (hprec j k h u))
  · refine ⟨⟨by simp, fun _ hk => List.mem_range.mp hk⟩,
      ⟨hr.le.trans hj.le, fun k hk => (hb k hk).trans_lt hj⟩, ?_, ?_⟩
    · simpa [t] using hj.le
    · simp only [t, List.forall_mem_ofFn_iff, List.length_ofFn]
      exact fun j => ⟨hm.le, fun s => ⟨(a j s).isLt.trans_eq hw.2.1,
        hmono (Nat.le_add_right _ _), finish j s⟩⟩

/-! ### Binary size bounds -/

private theorem input_bounds {x : List Bool} {i : Input} (hx : bitDecode x = some i) :
    i.1.2.1.length < x.length + 1 ∧ i.1.2.2.1.length < x.length + 1 ∧
    i.2.length < x.length + 1 ∧ i.1.2.2.2.size ≤ x.length + 1 := by
  obtain ⟨b, a, rfl, h, ha⟩ := decoded_pair_parts hx
  obtain ⟨m, r, rfl, _, hr⟩ := decoded_pair_parts h
  obtain ⟨s, q, rfl, hs, hq⟩ := decoded_pair_parts hr
  obtain ⟨j, k, rfl, hj, hk⟩ := decoded_pair_parts hq
  have h₁ : i.2.length ≤ a.length := decoded_list_length_le ha
  have h₂ : i.1.2.1.length ≤ s.length := decoded_list_length_le hs
  have h₃ : i.1.2.2.1.length ≤ j.length := decoded_list_length_le hj
  have h₄ := length_normalizeNat_le k
  rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat, Option.some.inj hk] at h₄
  change i.1.2.2.2.size ≤ k.length + 1 at h₄
  simp only [List.length_append, length_delimit]
  omega

private theorem short {i : Input} {n : ℕ} {c : Cert} (hk : i.1.2.2.2.size ≤ n) (hc : small i n c) :
    (bitEncode c).length ≤ 43 * n ^ 3 + 2 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hc
  have hL := bounded_nat_list_encode_length_le c.1 n h₁.1 h₁.2
  have hR := bounded_nat_list_encode_length_le c.2.1 n h₂.1 h₂.2
  have hT : (bitEncode c.2.2).length ≤ listSize n (listSize n (4 + 3 * n)) := by
    refine list_bound h₃ fun row hr => list_bound (h₄ row hr).1 fun a ha => ?_
    obtain ⟨hm, hs, he⟩ := (h₄ row hr).2 a ha
    have hms : a.1.size ≤ 1 := Nat.size_le.mpr hm
    have hes := (Nat.size_le_size (le_min_iff.mp he).1).trans hk
    have hss := (Nat.size_le_size hs).trans hes
    rw [length_bitEncode_prod, length_bitEncode_prod a.2]
    simp only [BinaryNatEncoding.length_bitEncode]
    omega
  rw [length_bitEncode_prod, length_bitEncode_prod c.2]
  have hsq : n ≤ n ^ 2 := Nat.le_self_pow (by decide) _
  have hcube : n ^ 2 ≤ n ^ 3 := by simpa [pow_succ] using Nat.mul_le_mul_right n hsq
  unfold listSize at hT
  nlinarith

/-! ### From raw inputs to NP -/

/-- **`OMPM2|chains|C_max` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem multipurposeOpenShopTwoMachinesChainsMakespan_mem_NP :
    multipurposeOpenShopTwoMachinesChainsMakespanDec ∈ Cslib.Complexity.NP := by
  refine DecodedInputTests.mem_NP_of_checks (check := accepts)
    (good := fun i => WellFormed i ∧ MultipurposeOpenShopTwoMachinesChainsMakespanFeasible i)
    ?input ?cert (Polynomial.C 43 * (Polynomial.X + 1) ^ 3 + Polynomial.C 2)
    (fun x => ?_) testAccepts (fun _ _ h => sound h) (fun x i hx h => ?_)
  case input | cert =>
    repeat' first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  · cases hx : bitDecode (α := Input) x <;>
      simp [multipurposeOpenShopTwoMachinesChainsMakespanDec, hx]
  · obtain ⟨hm, hj, ha, hk⟩ := input_bounds hx
    obtain ⟨c, hac, hs⟩ := complete hm hj ha h.1 h.2
    exact ⟨c, hac, by simpa using short hk hs⟩

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesChainsMakespan
