/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MPM FLOW SHOP FMPM2|chains;p_ij=1|ΣT_i belongs to NP

Source:
P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), doi:10.1007/978-3-540-69516-5,
Chapter 10 (the MPM flow-shop model).
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsTotalTardinessDefs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# MPM flow shop with chains, unit operations and a bound on total tardiness

This module proves `mpmFlowShopTwoMachinesUnitChainsTotalTardiness_mem_NP`: the problem
`FMPM2|chains;p_ij=1|ΣT_i` belongs to NP.

The certificate lists the start time and machine of every operation, with the start times
compressed to the ranks of the occupied time slots, so all of them stay below `r n`. It also
lists every pair `(j, t)` with `d_j ≤ t < C_j`, which has `Σ_j T_j` entries, and a table of
indices for iterating over the input. The verifier needs only comparisons and list lookups.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsTotalTardiness

open MPMOpenShopTwoMachinesUnitChainsLateJobs
  (MPMOpenShopTwoMachinesUnitChainsLateJobsInstance WellFormed)
open MultipurposeFlowShopPrecedenceMakespan (IsPrecedenceSchedule completionTime)
open F3UnitChainsLateJobs (ChainsWellFormed)
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed)
open MetaMathlibExt BitstringEncoding DecodedInputTests
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

section Helpers

private abbrev Inst := MPMOpenShopTwoMachinesUnitChainsLateJobsInstance
private abbrev Domain := List (ℕ × List ℕ)
private abbrev Table := List (List (ℕ × ℕ))
private abbrev Cert := Domain × Table × List (ℕ × ℕ) × ℕ

-- Each entry witnesses a predecessor by its unary length.
private def indices (d : Domain) (i : Inst) : Prop :=
  (∃ e ∈ d, i.1.length = e.1) ∧
  (∃ e ∈ d, i.2.1.length = e.1) ∧
  (∃ e ∈ d, i.2.2.1.length = e.1) ∧
  ∀ e ∈ d, 0 < e.1 → ∃ b ∈ d, b.2.length = b.1 ∧ (0 :: b.2).length = e.1

private def each {X : Type} (d : Domain) (l : List X) (P : ℕ → Prop) : Prop :=
  ∀ e ∈ d, e.1 < l.length → P e.1

private def stageCheck (i : Inst) (d : Domain) : Prop :=
  0 < i.1.length ∧
  (∀ m ∈ i.1, 0 < m.length ∧ ∀ k ∈ m, k < 2) ∧
  each d i.1 fun s => each d i.1 fun t =>
    (∀ k ∈ i.1.getD s [], k ∈ i.1.getD t []) →
    (∀ k ∈ i.1.getD t [], k ∈ i.1.getD s []) → s = t

private def arcCheck (i : Inst) (d : Domain) : Prop :=
  (∀ e ∈ i.2.2.1, e.1 < i.2.1.length ∧ e.2 < i.2.1.length) ∧
  each d i.2.2.1 fun s => each d i.2.2.1 fun t =>
    ((i.2.2.1.getD s (0, 0)).1 = (i.2.2.1.getD t (0, 0)).1 → s = t) ∧
    ((i.2.2.1.getD s (0, 0)).2 = (i.2.2.1.getD t (0, 0)).2 → s = t)

private def op (T : Table) (j s : ℕ) := (T.getD j []).getD s (0, 0)

-- A time `t` with `d_j ≤ t ≤ σ j s` must appear as a pair `(j, t)` of the tardiness list.
private def localCheck (i : Inst) (w : Cert) : Prop :=
  w.2.2.1.length = w.2.2.2 ∧ ¬ i.2.2.2 < w.2.2.2 ∧
  each w.1 i.2.1 fun j => each w.1 i.1 fun s =>
    (op w.2.1 j s).2 ∈ i.1.getD s [] ∧ (∃ e ∈ w.1, (op w.2.1 j s).1 = e.1) ∧
    ∀ e ∈ w.1, ¬ e.1 < i.2.1.getD j 0 → ¬ (op w.2.1 j s).1 < e.1 →
      ∃ p ∈ w.2.2.1, p.1 = j ∧ p.2 = e.1

private def stageOrder (i : Inst) (w : Cert) : Prop :=
  each w.1 i.2.1 fun j => ∀ e ∈ w.1, ∀ b ∈ w.1, b.2.length = b.1 →
    (0 :: b.2).length = e.1 → e.1 < i.1.length → (op w.2.1 j b.1).1 < (op w.2.1 j e.1).1

private def conflicts (i : Inst) (w : Cert) : Prop :=
  each w.1 i.2.1 fun j => each w.1 i.1 fun s =>
  each w.1 i.2.1 fun k => each w.1 i.1 fun t =>
    (op w.2.1 j s).1 = (op w.2.1 k t).1 → (op w.2.1 j s).2 = (op w.2.1 k t).2 → j = k ∧ s = t

private def ordered (i : Inst) (w : Cert) : Prop :=
  ∀ e ∈ i.2.2.1, each w.1 i.1 fun s => each w.1 i.1 fun t =>
    (op w.2.1 e.1 s).1 < (op w.2.1 e.2 t).1

private def check (z : Inst × Cert) : Prop :=
  indices z.2.1 z.1 ∧ stageCheck z.1 z.2.1 ∧ arcCheck z.1 z.2.1 ∧
    localCheck z.1 z.2 ∧ stageOrder z.1 z.2 ∧ conflicts z.1 z.2 ∧ ordered z.1 z.2

-- The verifier expands nested loops over two jobs and two stages.
private theorem polyCheck : Checks check := by
  unfold check indices stageCheck arcCheck localCheck stageOrder conflicts ordered op each
  repeat' first
    | apply Checks.and
    | apply Checks.all
    | apply Checks.any
    | apply Checks.not
    | apply Checks.imp
    | apply Checks.lengthEq
    | apply Decoded.Reads.ltLen
    | apply Checks.lt
    | apply Checks.eq
    | apply Checks.mem
    | apply Decoded.Reads.getD
    | apply Decoded.Reads.cons
    | apply Reads.fst
    | apply Reads.snd
    | exact Reads.self
    | apply Reads.const

private theorem each_iff {X : Type} {d : Domain} {i : Inst} (hi : indices d i)
    {l : List X} (hl : ∃ e ∈ d, l.length = e.1) (P : ℕ → Prop) :
    each d l P ↔ ∀ j : Fin l.length, P j.val := by
  have down (n : ℕ) (hn : ∃ e ∈ d, n = e.1) (j : ℕ) (hj : j ≤ n) :
      ∃ e ∈ d, j = e.1 := by
    induction n with
    | zero => simpa [show j = 0 by omega] using hn
    | succ n ih =>
      rcases eq_or_lt_of_le hj with rfl | h
      · exact hn
      obtain ⟨e, he, en⟩ := hn
      obtain ⟨b, hb, h₁, h₂⟩ := hi.2.2.2 e he (by omega)
      rw [List.length_cons] at h₂
      exact ih ⟨b, hb, by omega⟩ (by omega)
  constructor
  · intro h j
    obtain ⟨e, he, ej⟩ := down _ hl j j.isLt.le
    rw [ej]
    exact h e he (ej ▸ j.isLt)
  · exact fun h e _ he => h ⟨e.1, he⟩

private theorem getD_fin {X : Type} (l : List X) (j : Fin l.length) (d : X) :
    l.getD j.val d = l.get j := List.getD_eq_getElem _ _ j.isLt

private theorem stage_iff {i : Inst} {d : Domain} (hi : indices d i) :
    stageCheck i d ↔ StagesWellFormed 2 i.1 ∧ ∀ m ∈ i.1, m ≠ [] := by
  simp only [stageCheck, each_iff hi hi.1, getD_fin, StagesWellFormed,
    List.length_pos_iff, List.nodup_iff_injective_get]
  constructor
  · rintro ⟨h, hm, hu⟩
    refine ⟨⟨h, fun m h' => (hm m h').2, ?_⟩, fun m h' => (hm m h').1⟩
    intro s t he
    simp only [List.get_eq_getElem, List.getElem_map] at he
    exact Fin.ext (hu ⟨s.val, by simpa using s.isLt⟩ ⟨t.val, by simpa using t.isLt⟩
      (fun k hk => List.mem_toFinset.mp (he ▸ List.mem_toFinset.mpr hk))
      (fun k hk => List.mem_toFinset.mp (he.symm ▸ List.mem_toFinset.mpr hk)))
  · rintro ⟨⟨h, hb, hu⟩, hn⟩
    refine ⟨h, fun m hm => ⟨hn m hm, hb m hm⟩, fun s t hst hts => ?_⟩
    have he : (i.1.get s).toFinset = (i.1.get t).toFinset := by
      ext k
      simp only [List.mem_toFinset]
      exact ⟨hst k, hts k⟩
    have heq := hu (a₁ := ⟨s.val, by simp⟩) (a₂ := ⟨t.val, by simp⟩)
      (by simpa using he)
    simpa using congrArg Fin.val heq

private theorem unit_disjoint (s t : ℕ) :
    Disjoint (Finset.Ico s (s + 1)) (Finset.Ico t (t + 1)) ↔ s ≠ t := by
  simp [Nat.Ico_succ_singleton]

private theorem arc_iff {i : Inst} {d : Domain} (hi : indices d i)
    (acyclic : ∀ j, ¬ Relation.TransGen (fun j k => (j, k) ∈ i.2.2.1) j j) :
    arcCheck i d ↔ ChainsWellFormed i.2.1.length i.2.2.1 := by
  simp only [arcCheck, each_iff hi hi.2.2.1, getD_fin, ChainsWellFormed,
    List.nodup_iff_injective_get]
  constructor
  · rintro ⟨hb, hu⟩
    refine ⟨fun s t h => Fin.ext ((hu s t).1 (congrArg Prod.fst h)), hb, ?_, ?_, acyclic⟩
    · intro a ha b hb he
      obtain ⟨s, rfl⟩ := List.mem_iff_get.mp ha
      obtain ⟨t, rfl⟩ := List.mem_iff_get.mp hb
      exact congrArg _ (Fin.ext ((hu s t).1 he))
    · intro a ha b hb he
      obtain ⟨s, rfl⟩ := List.mem_iff_get.mp ha
      obtain ⟨t, rfl⟩ := List.mem_iff_get.mp hb
      exact congrArg _ (Fin.ext ((hu s t).2 he))
  · rintro ⟨hn, hb, hs, ht, -⟩
    exact ⟨hb, fun s t =>
      ⟨fun h => congrArg Fin.val (hn (hs _ (List.get_mem _ _) _ (List.get_mem _ _) h)),
       fun h => congrArg Fin.val (hn (ht _ (List.get_mem _ _) _ (List.get_mem _ _) h))⟩⟩

private theorem down {d : Domain} {i : Inst} (hi : indices d i) (n : ℕ)
    (hn : ∃ e ∈ d, n = e.1) (j : ℕ) (hj : j ≤ n) : ∃ e ∈ d, j = e.1 := by
  induction n with
  | zero => simpa [show j = 0 by omega] using hn
  | succ n ih =>
    rcases eq_or_lt_of_le hj with rfl | h
    · exact hn
    obtain ⟨e, he, en⟩ := hn
    obtain ⟨b, hb, h₁, h₂⟩ := hi.2.2.2 e he (by omega)
    rw [List.length_cons] at h₂
    exact ih ⟨b, hb, by omega⟩ (by omega)

private abbrev J (i : Inst) := Fin i.2.1.length
private abbrev S (i : Inst) := Fin i.1.length

/-- The pairs `(j, t)` with `d_j ≤ t < C_j`; there are `Σ_j T_j` of them. -/
private def tard (i : Inst) (σ : J i → S i → ℕ) : Finset (Σ _ : J i, ℕ) :=
  Finset.univ.sigma fun j => Finset.Ico (i.2.1.get j) (completionTime (fun _ _ => 1) σ j)

private theorem card_tard (i : Inst) (σ : J i → S i → ℕ) :
    (tard i σ).card = ∑ j, (completionTime (fun _ _ => 1) σ j - i.2.1.get j) := by
  simp only [tard, Finset.card_sigma, Nat.card_Ico]

private theorem lt_completion {i : Inst} {σ : J i → S i → ℕ} {j : J i} {t : ℕ} :
    t < completionTime (fun _ _ => 1) σ j ↔ ∃ s, t ≤ σ j s := by
  simp [completionTime, Finset.lt_sup_iff]

private theorem sound {i : Inst} {w : Cert} (hc : check (i, w)) :
    WellFormed i ∧ MPMFlowShopTwoMachinesUnitChainsTotalTardinessFeasible i := by
  obtain ⟨hi, hs, ha, hl, hso, hf, ho⟩ := hc
  obtain ⟨hs, hn⟩ := (stage_iff hi).mp hs
  simp only [ordered, each_iff hi hi.1] at ho
  have ac : ∀ j, ¬ Relation.TransGen (fun j k => (j, k) ∈ i.2.2.1) j j := by
    let s : S i := ⟨0, List.length_pos_iff.mpr hs.1⟩
    let f := fun j => (op w.2.1 j s).1
    have inc {j k : ℕ} (p : Relation.TransGen (fun j k => (j, k) ∈ i.2.2.1) j k) :
        f j < f k := by
      induction p with
      | single h => exact ho _ h s s
      | tail _ h ih => exact ih.trans (ho _ h s s)
    exact fun _ h => lt_irrefl _ (inc h)
  refine ⟨⟨hs, hn, (arc_iff hi ac).mp ha⟩, ?_⟩
  simp only [localCheck, conflicts, stageOrder, each_iff hi hi.1, each_iff hi hi.2.1,
    getD_fin] at hl hf hso
  obtain ⟨hl, hk, hm⟩ := hl
  let σ : J i → S i → ℕ := fun j s => (op w.2.1 j s).1
  let a : J i → S i → Fin 2 := fun j s =>
    ⟨(op w.2.1 j s).2, hs.2.1 _ (List.get_mem _ _) _ (hm j s).1⟩
  refine ⟨σ, a, ⟨⟨fun j s => (hm j s).1, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro j s hs₁
    obtain ⟨e, he, he₁⟩ := down hi _ hi.1 (s.val + 1) hs₁.le
    obtain ⟨b, hb, hb₁, hb₂⟩ := hi.2.2.2 e he (by omega)
    have h := hso j e he b hb hb₁ hb₂ (by omega)
    rw [List.length_cons] at hb₂
    have hbs : b.1 = s.val := by omega
    rw [hbs, ← he₁] at h
    exact h
  · intro j s k t h he
    apply (unit_disjoint _ _).mpr
    intro e
    obtain ⟨h₁, h₂⟩ := hf j s k t e (congrArg Fin.val he)
    exact h (Prod.ext (Fin.ext h₁) (Fin.ext h₂))
  · intro j k h t
    exact Finset.sup_le fun s _ => ho (j.val, k.val) h s t
  · rw [← card_tard]
    have hc : (tard i σ).card ≤ w.2.2.1.toFinset.card := by
      apply Finset.card_le_card_of_injOn (fun p => (p.1.val, p.2))
      · intro p hp
        obtain ⟨-, hp⟩ := Finset.mem_sigma.mp hp
        obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp hp
        obtain ⟨s, hs'⟩ := lt_completion.mp h₂
        obtain ⟨e, he, he₁⟩ := down hi _ (hm p.1 s).2.1 p.2 hs'
        obtain ⟨q, hq, hq₁, hq₂⟩ := (hm p.1 s).2.2 e he
          (by rw [← he₁]; exact not_lt.mpr h₁) (by rw [← he₁]; exact not_lt.mpr hs')
        have hpq : ((p.1.val, p.2) : ℕ × ℕ) = q := Prod.ext hq₁.symm (he₁.trans hq₂.symm)
        refine List.mem_toFinset.mpr ?_
        change (p.1.val, p.2) ∈ w.2.2.1
        rw [hpq]
        exact hq
      · intro p _ q _ h
        simp only [Prod.mk.injEq] at h
        exact Sigma.ext (Fin.ext h.1) (heq_of_eq h.2)
    exact hc.trans ((List.toFinset_card_le _).trans (hl.le.trans (not_lt.mp hk)))

/-! ## Compressing the time axis -/

private theorem compact {i : Inst}
    (h : MPMFlowShopTwoMachinesUnitChainsTotalTardinessFeasible i) :
    ∃ (σ : J i → S i → ℕ) (a : J i → S i → Fin 2),
      IsPrecedenceSchedule 2 i.1 i.2.2.1 σ a ∧
      (tard i σ).card ≤ i.2.2.2 ∧ ∀ j s, σ j s ≤ i.2.1.length * i.1.length := by
  obtain ⟨σ, a, ⟨⟨hm, hst, hd⟩, hp⟩, hl⟩ := h
  let slots := Finset.univ.image (fun p : J i × S i => σ p.1 p.2)
  let rank := fun t => (slots.filter (· < t)).card
  have mono {j k : J i} {s t : S i} (h : σ j s < σ k t) :
      rank (σ j s) < rank (σ k t) := by
    apply Finset.card_lt_card
    refine ⟨fun _ hu => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2.trans h⟩, ?_⟩
    intro he
    have hmem : σ j s ∈ slots := Finset.mem_image.mpr ⟨(j, s), Finset.mem_univ _, rfl⟩
    exact lt_irrefl _ (Finset.mem_filter.mp (he (Finset.mem_filter.mpr ⟨hmem, h⟩))).2
  have inj {j k : J i} {s t : S i} (h : rank (σ j s) = rank (σ k t)) :
      σ j s = σ k t := le_antisymm (not_lt.mp fun e => (mono e).ne h.symm)
        (not_lt.mp fun e => (mono e).ne h)
  have hrank (t : ℕ) : rank t ≤ t := le_trans
    (Finset.card_le_card fun u hu => Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
    (Finset.card_range t).le
  refine ⟨fun j s => rank (σ j s), a, ⟨⟨hm, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · exact fun j s hs => mono (hst j s hs)
  · exact fun j s k t h he => (unit_disjoint _ _).mpr fun e =>
      (unit_disjoint _ _).mp (hd j s k t h he) (inj e)
  · intro j k h t
    apply Finset.sup_le
    intro s hs
    apply mono
    exact Nat.succ_le_iff.mp ((Finset.le_sup (f := fun u => σ j u + 1) hs).trans (hp j k h t))
  · rw [card_tard]
    refine le_trans (Finset.sum_le_sum fun j _ => Nat.sub_le_sub_right ?_ _) hl
    exact Finset.sup_le fun s _ => (Nat.add_le_add_right (hrank _) 1).trans
      (Finset.le_sup (f := fun u => σ j u + 1) (Finset.mem_univ s))
  · intro j s
    exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp [J, S]))

private def domain (n : ℕ) : Domain :=
  (List.range (n + 1)).map fun k => (k, List.replicate k 0)

private theorem domain_ok {n : ℕ} {i : Inst} (hs : i.1.length ≤ n)
    (hj : i.2.1.length ≤ n) (ha : i.2.2.1.length ≤ n) : indices (domain n) i := by
  have mem (k : ℕ) (hk : k ≤ n) : (k, List.replicate k 0) ∈ domain n :=
    List.mem_map.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩
  refine ⟨⟨_, mem _ hs, rfl⟩, ⟨_, mem _ hj, rfl⟩, ⟨_, mem _ ha, rfl⟩, ?_⟩
  intro e he hp
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
  have hk' := List.mem_range.mp hk
  simp only at hp
  exact ⟨_, mem (k - 1) (by omega), by simp, by simp [Nat.sub_add_cancel hp]⟩

private def table {i : Inst} (σ : J i → S i → ℕ) (a : J i → S i → Fin 2) : Table :=
  List.ofFn fun j => List.ofFn fun s => (σ j s, (a j s).val)

private theorem op_table {i : Inst} (σ : J i → S i → ℕ) (a : J i → S i → Fin 2)
    (j : J i) (s : S i) : op (table σ a) j.val s.val = (σ j s, (a j s).val) := by
  simp [op, table, List.getD, j.isLt, s.isLt]

private theorem mem_domain {n k : ℕ} (hk : k ≤ n) : (k, List.replicate k 0) ∈ domain n :=
  List.mem_map.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩

private noncomputable def witness (n : ℕ) (i : Inst) (σ : J i → S i → ℕ)
    (a : J i → S i → Fin 2) : Cert :=
  (domain (n * n), table σ a, (tard i σ).toList.map fun p => (p.1.val, p.2), (tard i σ).card)

private theorem complete {n : ℕ} {i : Inst} (hi : indices (domain (n * n)) i)
    (hw : WellFormed i) {σ : J i → S i → ℕ} {a : J i → S i → Fin 2}
    (hs : IsPrecedenceSchedule 2 i.1 i.2.2.1 σ a) (hl : (tard i σ).card ≤ i.2.2.2)
    (hb : ∀ j s, σ j s ≤ n * n) : check (i, witness n i σ a) := by
  obtain ⟨⟨hm, hst, hd⟩, hp⟩ := hs
  refine ⟨hi, (stage_iff hi).mpr ⟨hw.1, hw.2.1⟩,
    (arc_iff hi hw.2.2.2.2.2.2).mpr hw.2.2, ?_, ?_, ?_, ?_⟩
  · simp only [witness, localCheck, each_iff hi hi.2.1, each_iff hi hi.1, op_table,
      getD_fin, List.length_map, Finset.length_toList]
    refine ⟨trivial, not_lt.mpr hl, fun j s => ⟨hm j s, ⟨_, mem_domain (hb j s), rfl⟩, ?_⟩⟩
    intro e _ h₁ h₂
    refine ⟨(j.val, e.1), List.mem_map.mpr ⟨⟨j, e.1⟩, Finset.mem_toList.mpr ?_, rfl⟩, rfl, rfl⟩
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      Finset.mem_Ico.mpr ⟨not_lt.mp h₁, lt_completion.mpr ⟨s, not_lt.mp h₂⟩⟩⟩
  · simp only [witness, stageOrder, each_iff hi hi.2.1]
    intro j e _ b _ hb₁ hb₂ hlt
    rw [List.length_cons] at hb₂
    have step (s t : S i) (e : t.val = s.val + 1) : σ j s < σ j t := by
      obtain ⟨t, ht⟩ := t
      simp only at e
      subst e
      exact hst j s ht
    have hbs : b.1 < i.1.length := by omega
    change (op (table σ a) j.val (⟨b.1, hbs⟩ : S i).val).1 <
      (op (table σ a) j.val (⟨e.1, hlt⟩ : S i).val).1
    rw [op_table, op_table]
    exact step _ _ (by simp only; omega)
  · simp only [witness, conflicts, each_iff hi hi.2.1, each_iff hi hi.1, op_table]
    intro j s k t he hm'
    by_contra hne
    exact (unit_disjoint _ _).mp (hd j s k t
      (fun e => hne ⟨congrArg (fun p => p.1.val) e, congrArg (fun p => p.2.val) e⟩)
      (Fin.ext hm')) he
  · simp only [witness, ordered, each_iff hi hi.1]
    intro e he s t
    obtain ⟨h₁, h₂⟩ := hw.2.2.2.1 e he
    let j : J i := ⟨e.1, h₁⟩
    let k : J i := ⟨e.2, h₂⟩
    change (op (table σ a) j.val s.val).1 < (op (table σ a) k.val t.val).1
    rw [op_table, op_table]
    exact (Finset.le_sup (f := fun u => σ j u + 1) (Finset.mem_univ s)).trans (hp j k he t)

/-! ## The certificate is short -/

private theorem len_domain (n : ℕ) :
    (bitEncode (domain n)).length ≤ (n + 1) * (2 * (3 * n + 1) + 1) := by
  have h := length_bitEncode_list_le (l := domain n) (m := 3 * n + 1) (by
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    have hk' := List.mem_range.mp hk
    have hr := length_bitEncode_list_le (l := List.replicate k (0 : ℕ)) (m := 0) (by
      intro c hc
      rw [List.eq_of_mem_replicate hc, BinaryNatEncoding.length_bitEncode]
      simp)
    have hn := size_le_self k
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    simp only [List.length_replicate] at hr
    omega)
  simpa [domain] using h

private theorem len_table {i : Inst} (σ : J i → S i → ℕ) (a : J i → S i → Fin 2) (n b : ℕ)
    (hj : i.2.1.length ≤ n) (hs : i.1.length ≤ n) (hb : ∀ j s, σ j s ≤ b) :
    (bitEncode (table σ a)).length ≤ n * (2 * (n * (2 * (2 * b + 2) + 1)) + 1) := by
  have h := length_bitEncode_list_le (l := table σ a) (m := n * (2 * (2 * b + 2) + 1)) (by
    intro row hrow
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
    have h := length_bitEncode_list_le (l := List.ofFn fun s => (σ j s, (a j s).val))
      (m := 2 * b + 2) (by
      intro e he
      obtain ⟨s, rfl⟩ := List.mem_ofFn.mp he
      have h₁ := size_le_self (σ j s)
      have h₂ := size_le_self (a j s).val
      have h₃ := hb j s
      have h₄ := (a j s).isLt
      simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      omega)
    rw [List.length_ofFn] at h
    exact h.trans (Nat.mul_le_mul_right _ hs))
  rw [show (table σ a).length = i.2.1.length by simp [table]] at h
  exact h.trans (Nat.mul_le_mul_right _ hj)

private theorem len_tard {i : Inst} (σ : J i → S i → ℕ) (n : ℕ) (hj : i.2.1.length ≤ n)
    (hb : ∀ j s, σ j s ≤ n * n) :
    (tard i σ).card ≤ n * (n * n + 1) ∧
      (bitEncode ((tard i σ).toList.map fun p => (p.1.val, p.2))).length ≤
        n * (n * n + 1) * (2 * (2 * n + 1 + n * n) + 1) := by
  have hC (j : J i) : completionTime (fun _ _ => 1) σ j ≤ n * n + 1 :=
    Finset.sup_le fun s _ => Nat.add_le_add_right (hb j s) 1
  have hc : (tard i σ).card ≤ n * (n * n + 1) := by
    rw [card_tard]
    calc ∑ j, (completionTime (fun _ _ => 1) σ j - i.2.1.get j)
        ≤ ∑ _j : J i, (n * n + 1) := Finset.sum_le_sum fun j _ => (Nat.sub_le _ _).trans (hC j)
      _ = i.2.1.length * (n * n + 1) := by simp
      _ ≤ n * (n * n + 1) := Nat.mul_le_mul_right _ hj
  refine ⟨hc, ?_⟩
  have h := length_bitEncode_list_le (l := (tard i σ).toList.map fun p => (p.1.val, p.2))
    (m := 2 * n + 1 + n * n) (by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    obtain ⟨-, hp⟩ := Finset.mem_sigma.mp (Finset.mem_toList.mp hp)
    have h₁ := size_le_self p.1.val
    have h₂ := size_le_self p.2
    have h₃ := p.1.isLt
    have h₄ := (Finset.mem_Ico.mp hp).2
    have h₅ := hC p.1
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega)
  rw [List.length_map, Finset.length_toList] at h
  exact h.trans (Nat.mul_le_mul_right _ hc)

private theorem len_witness {i : Inst} (σ : J i → S i → ℕ) (a : J i → S i → Fin 2) (n : ℕ)
    (hj : i.2.1.length ≤ n) (hs : i.1.length ≤ n) (hb : ∀ j s, σ j s ≤ n * n) :
    (bitEncode (witness n i σ a)).length ≤ 1024 * (n + 1) ^ 6 := by
  have hd := len_domain (n * n)
  have ht := len_table σ a n (n * n) hj hs hb
  obtain ⟨hc, hl⟩ := len_tard σ n hj hb
  have hc' := (size_le_self (tard i σ).card).trans hc
  simp only [witness, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  nlinarith [Nat.zero_le n, Nat.zero_le (n * n), Nat.zero_le (n * n * n),
    Nat.zero_le (n * n * n * n), Nat.zero_le (n * n * n * n * n)]

/-! ## The verifier -/

private theorem lengths {x : List Bool} {i : Inst} (hx : bitDecode x = some i) :
    i.1.length ≤ x.length ∧ i.2.1.length ≤ x.length ∧ i.2.2.1.length ≤ x.length := by
  obtain ⟨p, r, rfl, -, hr⟩ := decoded_pair_parts (a := i.1) (b := i.2) hx
  refine ⟨decoded_fst_list_length_le (as := i.1) (b := i.2) hx, ?_⟩
  have h := decoded_fst_list_length_le (as := i.2.1) (b := i.2.2) hr
  have k := decoded_middle_list_length_le (a := i.2.1) (bs := i.2.2.1) (c := i.2.2.2) hr
  simp only [List.length_append]
  omega

end Helpers

/-- **MPM FLOW SHOP FMPM2|chains;p_ij=1|ΣT_i belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem mpmFlowShopTwoMachinesUnitChainsTotalTardiness_mem_NP :
    mpmFlowShopTwoMachinesUnitChainsTotalTardinessDec ∈ Cslib.Complexity.NP
    := by
  have hi : PolyDecodable Inst := fun _ h => h.comp (Decodable.isSome (α := Inst))
  have hc : PolyDecodable Cert := fun _ h => h.comp (Decodable.isSome (α := Cert))
  refine DecodedInputTests.mem_NP_of_checks
    (good := fun i => WellFormed i ∧ MPMFlowShopTwoMachinesUnitChainsTotalTardinessFeasible i)
    (check := fun i w => check (i, w)) hi hc
    (Polynomial.C 1024 * (Polynomial.X + 1) ^ 6) (fun x => ?_) polyCheck
    (fun _ _ h => sound h) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := Inst) x <;>
      simp [mpmFlowShopTwoMachinesUnitChainsTotalTardinessDec, hx]
  · obtain ⟨hw, hf⟩ := h
    obtain ⟨σ, a, hs, hl, hb⟩ := compact hf
    obtain ⟨h₁, h₂, h₃⟩ := lengths hx
    have hb' : ∀ j s, σ j s ≤ x.length * x.length := fun j s =>
      (hb j s).trans (Nat.mul_le_mul h₂ h₁)
    have hd : indices (domain (x.length * x.length)) i :=
      domain_ok (h₁.trans (Nat.le_mul_self _)) (h₂.trans (Nat.le_mul_self _))
        (h₃.trans (Nat.le_mul_self _))
    exact ⟨witness x.length i σ a, complete hd hw hs hl hb',
      by simpa using len_witness σ a x.length h₂ h₁ hb'⟩

end MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsTotalTardiness
