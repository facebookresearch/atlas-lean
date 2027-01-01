/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsTotalTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.OfFn
import Mathlib.Order.Fin.Basic

/-!
# NP membership for the two-machine MPT flow shop with unit chains and total tardiness

Rank the occupied start times to remove idle slots. A short certificate then lists the
start times, a downward-closed table of indices and a ticket for each pair `(j, t)` with
`d_j ≤ t < C_j`. Requiring all such tickets and at most `K` entries checks the sum without
iterating up to a binary input number. The start times also witness acyclicity of the arcs.

The verifier is built compositionally on possibly noncanonical encodings. Each quantifier
runs over frames actually present in the input or certificate.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsTotalTardiness

open MPMOpenShopTwoMachinesUnitChainsLateJobs (MPMOpenShopTwoMachinesUnitChainsLateJobsInstance)
open MPTFlowShopTwoMachinesUnitChainsLateJobs (WellFormed)
open MultipurposeFlowShopPrecedenceMakespan (completionTime StagesWellFormed)
open MultiprocessorTaskFlowShopPrecedenceMakespan (IsMPTPrecedenceSchedule IsMPTFlowShopSchedule)
open F3UnitChainsLateJobs (ChainsWellFormed)
open BitstringEncoding DecodedInputTests
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (size_le_self)

private abbrev Input := MPMOpenShopTwoMachinesUnitChainsLateJobsInstance
private abbrev Indices := List (ℕ × List ℕ)
private abbrev Rows := List (List ℕ)
private abbrev Pairs := List (ℕ × ℕ)
private abbrev Cert := Indices × Rows × Pairs

/-! ## The certificate checks -/

private def Has (d : Indices) (n : ℕ) := ∃ a ∈ d, n = a.1

-- The unary column lets a frame count check a successor, even for noncanonical numbers.
private def Closed (d : Indices) :=
  ∀ a ∈ d, 0 < a.1 → ∃ b ∈ d, b.2.length = b.1 ∧ (0 :: b.2).length = a.1

private def Each {α : Type} (d : Indices) (xs : List α) (P : ℕ → Prop) :=
  ∀ a ∈ d, a.1 < xs.length → P a.1

private def start (r : Rows) (j s : ℕ) := (r.getD j []).getD s 0

private def stages (d : Indices) (μ : Rows) :=
  0 < μ.length ∧ (∀ m ∈ μ, ∀ k ∈ m, k < 2) ∧
    Each d μ fun s => Each d μ fun t =>
      (∀ k ∈ μ.getD s [], k ∈ μ.getD t []) → (∀ k ∈ μ.getD t [], k ∈ μ.getD s []) → s = t

private def arcs (d : Indices) (due : List ℕ) (ps : Pairs) :=
  (∀ p ∈ ps, p.1 < due.length ∧ p.2 < due.length) ∧
    Each d ps fun a => Each d ps fun b =>
      ((ps.getD a (0, 0)).1 = (ps.getD b (0, 0)).1 → a = b) ∧
      ((ps.getD a (0, 0)).2 = (ps.getD b (0, 0)).2 → a = b)

private def timing (d : Indices) (r μ : Rows) (due : List ℕ) (ps : Pairs) :=
  (Each d due fun j => Each d μ fun s => Each d μ fun t =>
    s < t → start r j s < start r j t) ∧
  (Each d due fun j => Each d μ fun s => Each d due fun k => Each d μ fun t =>
    start r j s = start r k t → ∀ m ∈ μ.getD s [], m ∈ μ.getD t [] → j = k ∧ s = t) ∧
  ∀ p ∈ ps, Each d μ fun s => Each d μ fun t => start r p.1 s < start r p.2 t

private def account (d : Indices) (r μ : Rows) (due : List ℕ) (tickets : Pairs) :=
  Each d due fun j => Each d μ fun s =>
    Has d (start r j s) ∧ ∀ a ∈ d, ¬ a.1 < due.getD j 0 → ¬ start r j s < a.1 →
      ∃ p ∈ tickets, p.1 = j ∧ p.2 = a.1

private def Accept (i : Input) (c : Cert) :=
  Closed c.1 ∧ Has c.1 i.1.length ∧ Has c.1 i.2.1.length ∧ Has c.1 i.2.2.1.length ∧
  stages c.1 i.1 ∧ arcs c.1 i.2.1 i.2.2.1 ∧ timing c.1 c.2.1 i.1 i.2.1 i.2.2.1 ∧
  account c.1 c.2.1 i.1 i.2.1 c.2.2 ∧ ¬ i.2.2.2 < c.2.2.length

private theorem test_accept : Checks (fun a : Input × Cert => Accept a.1 a.2) := by
  simp only [Accept, Closed, Has, stages, arcs, timing, account, Each, start]
  repeat' first
    | apply Checks.and
    | apply Checks.all
    | apply Checks.any
    | apply Checks.not
    | apply Checks.imp
    | apply Decoded.Reads.ltLen
    | apply Checks.lengthEq
    | apply Checks.mem
    | apply Checks.lt
    | apply Checks.eq
    | exact Reads.self
    | apply Reads.fst
    | apply Reads.snd
    | apply Decoded.Reads.getD
    | apply Decoded.Reads.cons
    | apply Reads.const

/-! ## Interpreting the loops -/

private theorem Closed.down {d : Indices} (hd : Closed d) {n m : ℕ} (hn : Has d n)
    (h : m ≤ n) : Has d m := by
  induction h using Nat.decreasingInduction with
  | self => exact hn
  | of_succ k _ ih =>
    obtain ⟨a, ha, he⟩ := ih
    obtain ⟨b, hb, hb₁, hb₂⟩ := hd a ha (by omega)
    rw [List.length_cons] at hb₂
    exact ⟨b, hb, by omega⟩

private theorem each_iff {α : Type} {d : Indices} {xs : List α} (hd : Closed d)
    (hx : Has d xs.length) (P : ℕ → Prop) : Each d xs P ↔ ∀ i : Fin xs.length, P i.val := by
  constructor
  · intro h i
    obtain ⟨a, ha, e⟩ := hd.down hx i.isLt.le
    exact e.symm ▸ h a ha (e ▸ i.isLt)
  · exact fun h a _ ha => h ⟨a.1, ha⟩

private theorem stages_iff {d : Indices} {μ : Rows} (hd : Closed d) (hμ : Has d μ.length) :
    stages d μ ↔ StagesWellFormed 2 μ := by
  simp only [stages, StagesWellFormed, List.length_pos_iff, each_iff hd hμ]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro h i j he
    have hi : i.val < μ.length := by simpa using i.isLt
    have hj : j.val < μ.length := by simpa using j.isLt
    simp only [List.getElem_map] at he
    apply Fin.ext
    apply h ⟨i.val, hi⟩ ⟨j.val, hj⟩
    · simpa only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] using
        (show ∀ k ∈ μ[i.val], k ∈ μ[j.val] from fun k hk =>
          List.mem_toFinset.mp (he ▸ List.mem_toFinset.mpr hk))
    · simpa only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] using
        (show ∀ k ∈ μ[j.val], k ∈ μ[i.val] from fun k hk =>
          List.mem_toFinset.mp (he.symm ▸ List.mem_toFinset.mpr hk))
  · intro h i j h₁ h₂
    rw [List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ j.isLt] at h₁ h₂
    apply congrArg Fin.val (h (a₁ := ⟨i, by simp⟩) (a₂ := ⟨j, by simp⟩) ?_)
    simp only [List.getElem_map]
    ext k
    simp only [List.mem_toFinset]
    exact ⟨h₁ k, h₂ k⟩

private theorem order_of_steps {n : ℕ} {f : Fin n → ℕ}
    (h : ∀ s : Fin n, ∀ hs : s.val + 1 < n, f s + 1 ≤ f ⟨s.val + 1, hs⟩) : StrictMono f := by
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n => exact Fin.strictMono_iff_lt_succ.mpr fun i => h i.castSucc i.succ.isLt

private abbrev Schedule (i : Input) := Fin i.2.1.length → Fin i.1.length → ℕ

private def readRows (i : Input) (r : Rows) : Schedule i := fun j s => start r j s

private theorem edges_and_times {d : Indices} {μ : Rows} {due : List ℕ} {ps : Pairs} {r : Rows}
    (hd : Closed d) (hμ : Has d μ.length) (hn : Has d due.length) (hp : Has d ps.length)
    (hne : μ ≠ []) :
    arcs d due ps ∧ timing d r μ due ps ↔ ChainsWellFormed due.length ps ∧
      IsMPTPrecedenceSchedule μ ps (fun (j : Fin due.length) s => start r j s) := by
  simp only [arcs, timing, each_iff hd hp, each_iff hd hμ, each_iff hd hn,
    IsMPTPrecedenceSchedule, IsMPTFlowShopSchedule, Nat.Ico_succ_singleton,
    Finset.disjoint_singleton, completionTime, Finset.sup_le_iff, Finset.mem_univ, true_implies,
    UnitFlowShopPrecedenceMakespan.Prec]
  constructor
  · rintro ⟨⟨hb, hu⟩, ho, hc, he⟩
    have uniq (a b : Fin ps.length) :
        (ps[a.val].1 = ps[b.val].1 → a.val = b.val) ∧
        (ps[a.val].2 = ps[b.val].2 → a.val = b.val) := by
      simpa only [List.getD_eq_getElem _ _ a.isLt, List.getD_eq_getElem _ _ b.isLt] using hu a b
    refine ⟨⟨List.nodup_iff_injective_getElem.mpr ?_, hb, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro a b h
      exact Fin.ext ((uniq a b).1 (congrArg Prod.fst h))
    · intro p hmem q hq h
      obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hmem
      obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp hq
      have e : a = b := (uniq ⟨a, ha⟩ ⟨b, hb⟩).1 h
      subst b
      rfl
    · intro p hmem q hq h
      obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hmem
      obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp hq
      have e : a = b := (uniq ⟨a, ha⟩ ⟨b, hb⟩).2 h
      subst b
      rfl
    · let z : Fin μ.length := ⟨0, List.length_pos_iff.mpr hne⟩
      have inc : ∀ {a b}, Relation.TransGen (fun i j => (i, j) ∈ ps) a b →
          start r a z < start r b z := by
        intro a b hab
        induction hab with
        | single h => exact he _ h z z
        | tail _ h ih => exact lt_trans ih (he _ h z z)
      exact fun j h => lt_irrefl _ (inc h)
    · exact fun j s hs => ho j s ⟨s.val + 1, hs⟩ (Nat.lt_succ_self _)
    · rintro j s k t hne' ⟨m, hm, hm'⟩ h
      have e := hc j s k t h m (by simpa [List.get_eq_getElem] using hm)
        (by simpa [List.get_eq_getElem] using hm')
      exact hne' (Prod.ext (Fin.ext e.1) (Fin.ext e.2))
    · exact fun i j h t s => he _ h s t
  · rintro ⟨⟨hu, hb, hl, hr, _⟩, ⟨ho, hc⟩, he⟩
    refine ⟨⟨hb, ?_⟩, ?_, ?_, ?_⟩
    · intro a b
      rw [List.getD_eq_getElem _ _ a.isLt, List.getD_eq_getElem _ _ b.isLt]
      have inj (h : ps[a.val] = ps[b.val]) : a.val = b.val :=
        congrArg Fin.val (List.nodup_iff_injective_getElem.mp hu (a₁ := a) (a₂ := b) h)
      exact ⟨fun h => inj (hl _ (List.getElem_mem a.isLt) _ (List.getElem_mem b.isLt) h),
        fun h => inj (hr _ (List.getElem_mem a.isLt) _ (List.getElem_mem b.isLt) h)⟩
    · exact fun j s t h => order_of_steps (f := fun u => start r j u) (ho j) h
    · intro j s k t h m hm hm'
      have e : (j, s) = (k, t) := by
        by_contra hn'
        exact hc j s k t hn' ⟨m, by simpa [List.get_eq_getElem] using hm,
          by simpa [List.get_eq_getElem] using hm'⟩ h
      cases e
      exact ⟨rfl, rfl⟩
    · intro p h s t
      exact he ⟨p.1, (hb p h).1⟩ ⟨p.2, (hb p h).2⟩ h t s

/-! ## Accounting for late time slots -/

private def late (i : Input) (σ : Schedule i) : Finset (ℕ × ℕ) :=
  (Finset.univ.sigma fun j : Fin i.2.1.length =>
    Finset.Ico (i.2.1.get j) (completionTime (fun _ _ => 1) σ j)).image fun p => (p.1.val, p.2)

private theorem card_late (i : Input) (σ : Schedule i) :
    (late i σ).card = ∑ j, (completionTime (fun _ _ => 1) σ j - i.2.1.get j) := by
  unfold late
  rw [Finset.card_image_of_injective, Finset.card_sigma]
  · simp only [Nat.card_Ico]
  · rintro ⟨j, t⟩ ⟨k, u⟩ h
    obtain ⟨rfl, rfl⟩ : j = k ∧ t = u := ⟨Fin.ext (congrArg Prod.fst h), congrArg Prod.snd h⟩
    rfl

private theorem accept_sound {i : Input} {c : Cert} (h : Accept i c) :
    WellFormed i ∧ MPTFlowShopTwoMachinesUnitChainsTotalTardinessFeasible i := by
  obtain ⟨hd, hμ, hn, hp, hw, ha, ht, hc, hk⟩ := h
  have hs := (stages_iff hd hμ).mp hw
  obtain ⟨hch, hsch⟩ := (edges_and_times hd hμ hn hp hs.1).mp ⟨ha, ht⟩
  refine ⟨⟨hs, hch⟩, readRows i c.2.1, hsch, ?_⟩
  rw [← card_late i]
  apply le_trans _ ((List.toFinset_card_le c.2.2).trans (le_of_not_gt hk))
  apply Finset.card_le_card
  simp only [account, each_iff hd hn, each_iff hd hμ] at hc
  intro p hmem
  obtain ⟨⟨j, t⟩, hslot, rfl⟩ := Finset.mem_image.mp hmem
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp (Finset.mem_sigma.mp hslot).2
  obtain ⟨s, _, hts⟩ := Finset.lt_sup_iff.mp hhi
  have hl : t ≤ start c.2.1 j s := Nat.le_of_lt_succ hts
  obtain ⟨a, ha, he⟩ := hd.down (hc j s).1 hl
  obtain ⟨q, hq, hj, ht⟩ := (hc j s).2 a ha
    (by rw [List.getD_eq_getElem _ _ j.isLt, ← he]; exact not_lt.mpr hlo)
    (by rw [← he]; exact not_lt.mpr hl)
  exact List.mem_toFinset.mpr ((show q = (j.val, t) from Prod.ext hj (ht.trans he.symm)) ▸ hq)

private def writeRows (i : Input) (σ : Schedule i) : Rows :=
  List.ofFn fun j => List.ofFn (σ j)

private theorem read_written (i : Input) (σ : Schedule i) : readRows i (writeRows i σ) = σ := by
  funext j s
  simp [readRows, start, writeRows]

private def table (m : ℕ) : Indices := (List.range (m + 1)).map fun t => (t, List.replicate t 0)

private theorem table_has {m n : ℕ} (h : n ≤ m) : Has (table m) n :=
  ⟨_, List.mem_map.mpr ⟨n, List.mem_range.mpr (Nat.lt_succ_of_le h), rfl⟩, rfl⟩

private theorem table_closed (m : ℕ) : Closed (table m) := by
  intro a ha h
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp ha
  cases n with
  | zero => exact False.elim (lt_irrefl 0 h)
  | succ n =>
    refine ⟨_, List.mem_map.mpr ⟨n, List.mem_range.mpr
      (Nat.lt_of_succ_lt (List.mem_range.mp hn)), rfl⟩, ?_⟩
    simp

private noncomputable def witness (i : Input) (σ : Schedule i) (m : ℕ) : Cert :=
  (table m, writeRows i σ, (late i σ).toList)

private theorem accept_witness {i : Input} {σ : Schedule i} {m : ℕ} (hw : WellFormed i)
    (hs : IsMPTPrecedenceSchedule i.1 i.2.2.1 σ)
    (hk : (late i σ).card ≤ i.2.2.2) (hμ : i.1.length ≤ m) (hn : i.2.1.length ≤ m)
    (hp : i.2.2.1.length ≤ m) (hb : ∀ j s, σ j s ≤ m) : Accept i (witness i σ m) := by
  have hd := table_closed m
  have ht : IsMPTPrecedenceSchedule i.1 i.2.2.1 (readRows i (writeRows i σ)) := by
    rwa [read_written]
  obtain ⟨ha, htime⟩ := (edges_and_times hd (table_has hμ) (table_has hn) (table_has hp)
    hw.1.1).mpr ⟨hw.2, ht⟩
  refine ⟨hd, table_has hμ, table_has hn, table_has hp, (stages_iff hd (table_has hμ)).mpr hw.1,
    ha, htime, ?_, by simpa [witness] using hk⟩
  simp only [witness, account, each_iff hd (table_has hn), each_iff hd (table_has hμ)]
  intro j s
  have e : start (writeRows i σ) j s = σ j s := congrFun (congrFun (read_written i σ) j) s
  rw [e, List.getD_eq_getElem _ _ j.isLt]
  refine ⟨table_has (hb j s), fun a _ hlo hhi => ⟨(j.val, a.1), ?_, rfl, rfl⟩⟩
  apply Finset.mem_toList.mpr
  refine Finset.mem_image.mpr ⟨⟨j, a.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
    Finset.mem_Ico.mpr ⟨le_of_not_gt hlo, ?_⟩⟩, rfl⟩
  exact Finset.lt_sup_iff.mpr ⟨s, Finset.mem_univ _, Nat.lt_succ_of_le (le_of_not_gt hhi)⟩

/-! ## Compressing time and bounding the certificate -/

private theorem compress {i : Input}
    (h : MPTFlowShopTwoMachinesUnitChainsTotalTardinessFeasible i) :
    ∃ σ : Schedule i, IsMPTPrecedenceSchedule i.1 i.2.2.1 σ ∧ (late i σ).card ≤ i.2.2.2 ∧
      ∀ j s, σ j s < i.2.1.length * i.1.length := by
  obtain ⟨σ, ⟨⟨ho, hc⟩, he⟩, hk⟩ := h
  let times := Finset.univ.image (Function.uncurry σ)
  let rank (t : ℕ) := (times.filter (· < t)).card
  have mem (j s) : σ j s ∈ times := Finset.mem_image.mpr ⟨(j, s), Finset.mem_univ _, rfl⟩
  have mono {j s k t} (h : σ j s < σ k t) : rank (σ j s) < rank (σ k t) := by
    apply Finset.card_lt_card
    refine ⟨Finset.monotone_filter_right _ (fun _ _ hu => lt_trans hu h), ?_⟩
    intro hsub
    exact lt_irrefl _ (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨mem j s, h⟩))).2
  have bound (t : ℕ) : rank t ≤ t := by
    calc
      rank t ≤ (Finset.range t).card := Finset.card_le_card fun _ hx =>
        Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
      _ = t := Finset.card_range _
  refine ⟨fun j s => rank (σ j s), ⟨⟨fun j s hs => mono (ho j s hs), ?_⟩, ?_⟩, ?_, ?_⟩
  · intro j s k t hne hm
    have hdis := hc j s k t hne hm
    simp only [Nat.Ico_succ_singleton, Finset.disjoint_singleton] at hdis ⊢
    exact (lt_or_gt_of_ne hdis).elim (fun h => (mono h).ne) (fun h => (mono h).ne')
  · intro j k hj t
    apply Finset.sup_le
    intro s hs
    exact mono (le_trans (Finset.le_sup (f := fun u => σ j u + 1) hs) (he j k hj t))
  · rw [card_late]
    refine le_trans (Finset.sum_le_sum fun j _ => Nat.sub_le_sub_right ?_ _) hk
    exact Finset.sup_le fun s hs =>
      (Nat.succ_le_succ (bound _)).trans (Finset.le_sup (f := fun u => σ j u + 1) hs)
  · intro j s
    have hr : rank (σ j s) < times.card :=
      Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨_, mem j s, lt_irrefl _⟩)
    simpa using lt_of_lt_of_le hr (Finset.card_image_le (s := Finset.univ))

-- Here m bounds the three input list lengths and all start times. The first two fields
-- of the certificate are themselves delimited; the final ticket list is not.
private def budget {R : Type} [Semiring R] (m : R) : R :=
  let b := m + 1
  let row := b * (2 * b + 1)
  let indices := b * (2 * (2 * b + 1 + row) + 1)
  let rows := b * (2 * row + 1)
  let tickets := b * b * (2 * (2 * b + b + 1) + 1)
  2 * indices + 1 + (2 * rows + 1 + tickets)

private theorem witness_length {i : Input} {σ : Schedule i} {m : ℕ}
    (hμ : i.1.length ≤ m) (hn : i.2.1.length ≤ m) (hb : ∀ j s, σ j s ≤ m) :
    (bitEncode (witness i σ m)).length ≤ budget m := by
  let b := m + 1
  let row := b * (2 * b + 1)
  have size {t : ℕ} (h : t ≤ m) : t.size ≤ b :=
    (size_le_self t).trans (Nat.le_succ_of_le h)
  have ht : (bitEncode (table m)).length ≤ b * (2 * (2 * b + 1 + row) + 1) := by
    apply Decoded.list_bound (by simp [table, b])
    intro p hp
    obtain ⟨n, hn', rfl⟩ := List.mem_map.mp hp
    have h := Nat.le_of_lt_succ (List.mem_range.mp hn')
    refine Decoded.pair_bound (by simpa using size h) ?_
    exact bounded_nat_list_encode_length_le _ b (by simpa using Nat.le_succ_of_le h) (by simp [b])
  have hr : (bitEncode (writeRows i σ)).length ≤ b * (2 * row + 1) := by
    apply Decoded.list_bound (by simpa [writeRows] using Nat.le_succ_of_le hn)
    rw [writeRows, List.forall_mem_ofFn_iff]
    intro j
    apply bounded_nat_list_encode_length_le _ b (by simpa using Nat.le_succ_of_le hμ)
    exact List.forall_mem_ofFn_iff.mpr fun s => Nat.lt_succ_of_le (hb j s)
  have hc (j) : completionTime (fun _ _ => 1) σ j ≤ b :=
    Finset.sup_le fun s _ => Nat.succ_le_succ (hb j s)
  have hl : (late i σ).toList.length ≤ b * b := by
    rw [Finset.length_toList, card_late]
    refine (Finset.sum_le_card_nsmul _ _ b (fun j _ => (Nat.sub_le _ _).trans (hc j))).trans ?_
    simpa using Nat.mul_le_mul_right b (Nat.le_succ_of_le hn)
  have hp : (bitEncode (late i σ).toList).length ≤ b * b * (2 * (2 * b + b + 1) + 1) := by
    apply Decoded.list_bound hl
    intro p h
    obtain ⟨⟨j, t⟩, hslot, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp h)
    have hlt : t < b := (Finset.mem_Ico.mp (Finset.mem_sigma.mp hslot).2).2.trans_le (hc j)
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ (size (j.isLt.le.trans hn)))
      (size (Nat.le_of_lt_succ hlt))) _
  exact Decoded.pair_bound ht (Decoded.pair_bound hr hp)

/-! ## Passing from decoded tests to bit strings -/

/-- **MPT FLOW SHOP FMPT2|chains;p_ij=1|ΣT_i belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem mptFlowShopTwoMachinesUnitChainsTotalTardiness_mem_NP :
    mptFlowShopTwoMachinesUnitChainsTotalTardinessDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hr := polyDecodable_list hl
  have hp := polyDecodable_list (polyDecodable_prod hn hn)
  have hi : PolyDecodable Input :=
    polyDecodable_prod hr (polyDecodable_prod hl (polyDecodable_prod hp hn))
  have hc : PolyDecodable Cert := polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn hl))
    (polyDecodable_prod hr hp)
  refine mem_NP_of_checks (good := fun i =>
    WellFormed i ∧ MPTFlowShopTwoMachinesUnitChainsTotalTardinessFeasible i)
    hi hc (budget (Polynomial.X * Polynomial.X + Polynomial.X)) (fun x => ?_)
    test_accept (fun _ _ h => accept_sound h) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := Input) x <;>
      simp [mptFlowShopTwoMachinesUnitChainsTotalTardinessDec, hx]
  · obtain ⟨σ, hs, hk, hb⟩ := compress h.2
    let m := x.length * x.length + x.length
    have hμ := decoded_fst_list_length_le hx
    have hn := decoded_middle_list_length_le hx
    have hp : i.2.2.1.length ≤ x.length := by
      obtain ⟨p, q, he, _, hq⟩ := decoded_pair_parts hx
      rw [he, List.length_append]
      exact (decoded_middle_list_length_le hq).trans (Nat.le_add_left _ _)
    have hsiz : x.length ≤ m := Nat.le_add_left _ _
    have hb' (j s) : σ j s ≤ m := (hb j s).le.trans
      ((Nat.mul_le_mul hn hμ).trans (Nat.le_add_right _ _))
    refine ⟨witness i σ m, accept_witness h.1 hs hk (hμ.trans hsiz) (hn.trans hsiz)
      (hp.trans hsiz) hb', ?_⟩
    simpa [budget, m] using witness_length (hμ.trans hsiz) (hn.trans hsiz) hb'

end MetaMathlibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsTotalTardiness
