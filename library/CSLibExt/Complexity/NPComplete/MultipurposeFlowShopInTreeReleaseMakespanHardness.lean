/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeFlowShopInTreeReleaseMakespanDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import Mathlib.Data.Finset.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD

/-!
# SAT reduces to the unit-time in-tree flow shop with release dates

We reduce through INDEPENDENT-SET.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopInTreeReleaseMakespan

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed Prec PrecedenceWellFormed
  IsPrecedenceSchedule completionTime)
open Finset Cslib.Complexity.Karp

-- A row tests whether at most one of its marked vertices was selected.
private structure Board where
  n : ℕ
  k : ℕ
  rows : ℕ
  mark : ℕ → ℕ → Bool

namespace Board

variable (g : Board)

-- The last two slots start at d and d + 1. Of the cap machines, pads occupy
-- all but n - k in the last slot when k ≤ n. Each even test slot releases
-- spare = cap - k fillers, and each odd one releases cap - 1.
private def d := 2 * g.rows
private def spare := g.rows * (g.n + 1) + g.n + 2
private def cap := g.spare + g.k
private def pads := g.rows * (g.n + 1) + 2 + 2 * g.k

-- A record stores the release date and a label. In a test row the label is the
-- successor vertex, or n + 1 for a filler. Vertex n is an extra, compulsory vertex.
private def probe (e v : ℕ) := (2 * e + (g.mark e v).toNat, v)

private def row (e : ℕ) :=
  (List.range (g.n + 1)).map (g.probe e) ++
    List.replicate g.spare (2 * e, g.n + 1) ++
    List.replicate (g.cap - 1) (2 * e + 1, g.n + 1)

private def jobs :=
  (List.range (g.n + 1)).map (g.d, ·) ++ List.replicate g.pads (g.d + 1, g.n + 1) ++
    (List.range g.rows).flatMap g.row

private def atJob (j : ℕ) := g.jobs.getD j (0, 0)

-- The compulsory vertex precedes the first pad. Include the transitive arcs too.
private def links (j : ℕ) : List (ℕ × ℕ) :=
  if (g.atJob j).1 < g.d then
    if (g.atJob j).2 < g.n then [(j, (g.atJob j).2)] else [(j, g.n), (j, g.n + 1)]
  else []

private def arcs := (g.n, g.n + 1) :: (List.range g.jobs.length).flatMap g.links

private def shop : MultipurposeFlowShopInTreeReleaseMakespanInstance :=
  (g.cap, [List.range g.cap], g.jobs.map Prod.fst, g.arcs, g.d + 2)

private theorem cap_pos : 0 < g.cap := by unfold cap spare; omega

private theorem long : g.n + 1 < g.jobs.length := by
  simp only [jobs, List.length_append, List.length_map, List.length_range, List.length_replicate,
    pads]
  omega

private theorem vertex {v : ℕ} (hv : v ≤ g.n) : g.atJob v = (g.d, v) := by
  rw [atJob, List.getD_eq_getElem _ _ (by have := g.long; omega)]
  simp [jobs, List.getElem_append_left, show v < g.n + 1 by omega]

private theorem terminal : g.atJob (g.n + 1) = (g.d + 1, g.n + 1) := by
  rw [atJob, List.getD_eq_getElem _ _ g.long]
  simp only [jobs]
  rw [List.getElem_append_left (by simp [pads]),
    List.getElem_append_right (by simp), List.getElem_replicate]

private theorem leaf {i : ℕ} (h : (g.atJob i).1 < g.d) : g.n + 1 < i := by
  by_cases hi : i ≤ g.n
  · rw [g.vertex hi] at h; exact False.elim (lt_irrefl _ h)
  by_contra! h'
  rw [show i = g.n + 1 by omega, g.terminal] at h
  simp at h

private theorem arc (i j : ℕ) : (i, j) ∈ g.arcs ↔
    i = g.n ∧ j = g.n + 1 ∨ i < g.jobs.length ∧ (g.atJob i).1 < g.d ∧
      (if (g.atJob i).2 < g.n then j = (g.atJob i).2 else j = g.n ∨ j = g.n + 1) := by
  have aux (a) : (i, j) ∈ g.links a ↔ i = a ∧ (g.atJob a).1 < g.d ∧
      (if (g.atJob a).2 < g.n then j = (g.atJob a).2 else j = g.n ∨ j = g.n + 1) := by
    unfold links
    split_ifs <;> simp_all [or_iff_not_imp_left]; tauto
  simp only [arcs, List.mem_cons, Prod.mk.injEq, List.mem_flatMap, List.mem_range, aux]
  simp

private theorem shape {i j : ℕ} (h : (i, j) ∈ g.arcs) :
    i < g.jobs.length ∧ (i = g.n ∧ j = g.n + 1 ∨ g.n + 1 < i ∧ j ≤ g.n + 1) := by
  rcases (g.arc i j).mp h with ⟨rfl, rfl⟩ | ⟨hi, hd, hj⟩
  · exact ⟨by have := g.long; omega, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨hi, Or.inr ⟨g.leaf hd, by split at hj <;> omega⟩⟩

private theorem closure {i : ℕ} (h : (i, g.n) ∈ g.arcs ∨ (i, g.n + 1) ∈ g.arcs)
    (hi : g.n + 1 < i) : (i, g.n) ∈ g.arcs ∧ (i, g.n + 1) ∈ g.arcs := by
  simp only [arc] at h ⊢
  split_ifs at * <;> grind

private theorem wellFormed : WellFormed g.shop := by
  have hn := g.long
  have hm := g.cap_pos
  simp only [WellFormed, shop, Job, ImmediateSuccessor, PrecedenceWellFormed, Prec]
  simp only [List.length_map]
  refine ⟨by simp [StagesWellFormed], by simp [List.range_ne_nil.mpr hm.ne'], ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨i, j⟩ h
    obtain ⟨hi, hj⟩ := g.shape h
    exact ⟨hi, by omega⟩
  · refine { irrefl := ?_, trans := ?_ }
    · intro i h
      have := g.shape h
      omega
    · intro i j k h h'
      have := g.shape h
      have := g.shape h'
      have hj : j.val = g.n := by omega
      have hk : k.val = g.n + 1 := by omega
      unfold Prec at h ⊢
      rw [hj] at h
      rw [hk]
      exact (g.closure (Or.inl h) (by omega)).2
  · have short (i j : Fin (g.jobs.map Prod.fst).length) (h : (i.val, j.val) ∈ g.arcs)
        (h' : ∀ c : Fin (g.jobs.map Prod.fst).length, ¬ ((i.val, c.val) ∈ g.arcs ∧
          (c.val, j.val) ∈ g.arcs)) (hi : g.n + 1 < i.val) : j.val ≠ g.n + 1 := by
      intro he
      rw [he] at h h'
      exact h' ⟨g.n, by rw [List.length_map]; omega⟩
        ⟨(g.closure (Or.inr h) hi).1, List.mem_cons_self⟩
    rintro i a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    have h₁ := short i a ha ha'
    have h₂ := short i b hb hb'
    have h₃ := g.shape ha
    have h₄ := g.shape hb
    simp only [arc] at ha hb
    apply Fin.ext
    split_ifs at ha hb <;> omega

-- Count jobs by their labels, retaining multiplicity even when release dates coincide.
private theorem count_range (p : ℕ → Bool) (n : ℕ) :
    (List.range n).countP p = ((range n).filter fun i => p i).card := by
  simpa [List.toFinset_range] using
    ((List.nodup_range (n := n)).card_eq_countP (P := fun i => p i = true)).symm

private theorem count_jobs (p : ℕ × ℕ → Bool) :
    g.jobs.countP p = ((range g.jobs.length).filter fun i => p (g.atJob i)).card := by
  rw [← count_range (fun i => p (g.atJob i))]
  change _ = (List.range g.jobs.length).countP (p ∘ g.atJob)
  rw [← List.countP_map]
  exact congrArg (List.countP p) (EmitClique.map_getD_range g.jobs (0, 0)).symm

private theorem single_stage : MultipurposeFlowShopInTreeReleaseMakespanFeasible g.shop ↔
    ∃ σ : Fin g.jobs.length → Fin 1 → ℕ, ∃ m : Fin g.jobs.length → Fin 1 → Fin g.cap,
      IsPrecedenceSchedule g.cap [List.range g.cap] g.arcs σ m ∧
      (∀ i u, (g.atJob (i : Fin _)).1 ≤ σ i u) ∧
        ∀ i, completionTime (fun _ _ => 1) σ i ≤ g.d + 2 := by
  have dates (i : Job g.shop) : releaseDate g.shop i = (g.atJob i).1 := by
    have h : i.val < g.jobs.length := by simpa [shop] using i.isLt
    rw [releaseDate, List.get_eq_getElem, atJob, List.getD_eq_getElem _ _ h]
    exact List.getElem_map Prod.fst
  unfold MultipurposeFlowShopInTreeReleaseMakespanFeasible
  simp only [dates]
  change (∃ σ : Fin (g.jobs.map Prod.fst).length → Fin 1 → ℕ,
    ∃ m : Fin (g.jobs.map Prod.fst).length → Fin 1 → Fin g.cap,
      IsPrecedenceSchedule g.cap [List.range g.cap] g.arcs σ m ∧
      (∀ i u, (g.atJob (i : Fin _)).1 ≤ σ i u) ∧
        ∀ i, completionTime (fun _ _ => 1) σ i ≤ g.d + 2) ↔ _
  rw [List.length_map]

-- On the one stage, choose a separate embedding into the machines at each time.
private theorem realize (f : ℕ × ℕ → ℕ)
    (hb : ∀ q ∈ g.jobs, q.1 ≤ f q ∧ f q < g.d + 2)
    (hp : ∀ i j, (i, j) ∈ g.arcs → f (g.atJob i) < f (g.atJob j))
    (hc : ∀ t, g.jobs.countP (fun q => decide (f q = t)) ≤ g.cap) :
    MultipurposeFlowShopInTreeReleaseMakespanFeasible g.shop := by
  let t (i : ℕ) := f (g.atJob i)
  let J (u : ℕ) := (range g.jobs.length).filter fun i => t i = u
  have room (u) : Nonempty (↥(J u) ↪ Fin g.cap) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa [count_jobs, J, t] using hc u
  let a (u : ℕ) := Classical.choice (room u)
  let cpu (i : Fin g.jobs.length) := a (t i) ⟨i, mem_filter.mpr ⟨mem_range.mpr i.isLt, rfl⟩⟩
  have inj (i j : Fin g.jobs.length) (ht : t i = t j) (he : cpu i = cpu j) : i = j := by
    have hm : j.val ∈ J (t i) := mem_filter.mpr ⟨mem_range.mpr j.isLt, ht.symm⟩
    have ha (u : ℕ) (hu : j.val ∈ J u) (heq : t j = u) : cpu j = a u ⟨j, hu⟩ := by
      subst u; rfl
    exact Fin.ext (congrArg Subtype.val ((a (t i)).injective (he.trans (ha _ hm ht.symm))))
  have times (i : Fin g.jobs.length) := hb (g.atJob i) (by
    rw [atJob, List.getD_eq_getElem _ _ i.isLt]; exact List.getElem_mem _)
  rw [g.single_stage]
  refine ⟨fun i _ => t i, fun i _ => cpu i, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro i s
    have : s = 0 := Subsingleton.elim (α := Fin 1) _ _
    subst s
    exact List.mem_range.mpr (cpu i).isLt
  · intro i s hs; simp at hs
  · intro i s j u hne he
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨hx₁, hx₂⟩ := mem_Ico.mp hx
    obtain ⟨hy₁, hy₂⟩ := mem_Ico.mp hy
    change t i ≤ x at hx₁
    change t j ≤ x at hy₁
    change x < t i + 1 at hx₂
    change x < t j + 1 at hy₂
    exact hne (Prod.ext (inj i j (by omega) he) (Subsingleton.elim (α := Fin 1) _ _))
  · intro i j h s
    exact Finset.sup_le fun _ _ => hp i j h
  · intro i _
    exact (times i).1
  · intro i
    exact Finset.sup_le fun _ _ => (times i).2

private def Valid (t : ℕ → ℕ) :=
  (∀ i < g.jobs.length, (g.atJob i).1 ≤ t i ∧ t i < g.d + 2) ∧
  (∀ i j, (i, j) ∈ g.arcs → t i < t j) ∧
  ∀ (p : ℕ × ℕ → Bool) (a b : ℕ),
    (∀ i < g.jobs.length, p (g.atJob i) → a ≤ t i ∧ t i < b) →
    g.jobs.countP p ≤ (b - a) * g.cap

private theorem extract (h : MultipurposeFlowShopInTreeReleaseMakespanFeasible g.shop) :
    ∃ t, g.Valid t := by
  rw [g.single_stage] at h
  obtain ⟨σ, m, ⟨⟨-, -, disj⟩, prec⟩, hr, hd⟩ := h
  let t (i : ℕ) := if hi : i < g.jobs.length then σ ⟨i, hi⟩ 0 else 0
  let a (i : ℕ) := if hi : i < g.jobs.length then (m ⟨i, hi⟩ 0).val else 0
  have finish (i : Fin g.jobs.length) : σ i 0 + 1 ≤ completionTime (fun _ _ => 1) σ i :=
    le_sup (f := fun s => σ i s + 1) (mem_univ _)
  refine ⟨t, ?_, ?_, ?_⟩
  · intro i hi
    rw [show t i = σ ⟨i, hi⟩ 0 by simp [t, hi]]
    exact ⟨hr ⟨i, hi⟩ 0, (finish _).trans (hd _)⟩
  · intro i j hij
    have := g.long
    obtain ⟨hi, h'⟩ := g.shape hij
    have hj : j < g.jobs.length := by omega
    simp only [t, dite_eq_left hi, dite_eq_left hj]
    exact (finish _).trans (prec ⟨i, hi⟩ ⟨j, hj⟩ hij 0)
  · intro p l u hwin
    rw [g.count_jobs, ← Nat.card_Ico l u, ← card_range g.cap, ← card_product]
    apply card_le_card_of_injOn (fun i => (t i, a i))
    · intro i hi
      obtain ⟨hi, hp⟩ := mem_filter.mp hi
      have hlt := mem_range.mp hi
      exact mem_product.mpr ⟨mem_Ico.mpr (hwin i hlt hp),
        mem_range.mpr (by simp [a, hlt])⟩
    · intro i hi j hj he
      have hi' := mem_range.mp (mem_filter.mp hi).1
      have hj' := mem_range.mp (mem_filter.mp hj).1
      simp only [Prod.mk.injEq, t, a, dite_eq_left hi', dite_eq_left hj'] at he
      by_contra hne
      have hdis := disj ⟨i, hi'⟩ 0 ⟨j, hj'⟩ 0 (by simp [hne]) (Fin.ext he.2)
      rw [he.1] at hdis
      exact disjoint_left.mp hdis (mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self _⟩)
        (mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self _⟩)

private theorem load (e : ℕ) (p : ℕ × ℕ → Bool) :
    (g.row e).countP p = ((range (g.n + 1)).filter fun v => p (g.probe e v)).card +
      (if p (2 * e, g.n + 1) then g.spare else 0) +
      (if p (2 * e + 1, g.n + 1) then g.cap - 1 else 0) := by
  simp only [row, List.countP_append, List.countP_replicate, List.countP_map, count_range,
    Function.comp_apply]

private theorem row_dates {q : ℕ × ℕ} {e : ℕ} (hq : q ∈ g.row e) :
    2 * e ≤ q.1 ∧ q.1 ≤ 2 * e + 1 := by
  simp only [row, List.mem_append, List.mem_map, List.mem_replicate] at hq
  rcases hq with ((⟨v, -, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩)
  · unfold probe; have := Bool.toNat_le (g.mark e v); omega
  · simp
  · simp

private theorem at_d {i : ℕ} (hi : i < g.jobs.length) (h : (g.atJob i).1 = g.d) : i ≤ g.n := by
  by_contra! hn
  rw [atJob, List.getD_eq_getElem _ _ hi] at h
  simp only [jobs, List.append_assoc] at h
  rw [List.getElem_append_right (by simp; omega)] at h
  have hh : ∃ q ∈ List.replicate g.pads (g.d + 1, g.n + 1) ++
      (List.range g.rows).flatMap g.row, q.1 = g.d := ⟨_, List.getElem_mem _, h⟩
  obtain ⟨q, hq, he⟩ := hh
  rcases List.mem_append.mp hq with hq | hq
  · rw [(List.mem_replicate.mp hq).2] at he; simp at he
  · obtain ⟨e, he', hq⟩ := List.mem_flatMap.mp hq
    have := List.mem_range.mp he'
    have := g.row_dates hq
    unfold d at he
    omega

-- After 2e + 1 the later rows already need two full slots apiece. The late fillers
-- in row e leave room for only one selected vertex marked in this row.
private theorem test (s : Finset ℕ) (hs : s ⊆ range (g.n + 1)) (hk : g.k + 1 ≤ s.card)
    (t : ℕ → ℕ) (ht : g.Valid t) (hearly : ∀ v ∈ s, t v = g.d) (hn : g.n ∈ s)
    (e : ℕ) (he : e < g.rows) : (s.filter fun v => g.mark e v).card ≤ 1 := by
  let p (q : ℕ × ℕ) := decide (2 * e + 1 ≤ q.1 ∧ q.1 < g.d ∧
    (q.2 = g.n + 1 ∨ q.2 ∈ s))
  have bound := ht.2.2 p (2 * e + 1) g.d (by
    intro i hi hp
    obtain ⟨hl, hu, hv⟩ := of_decide_eq_true hp
    refine ⟨hl.trans (ht.1 i hi).1, ?_⟩
    by_cases h : (g.atJob i).2 < g.n
    · have hmem : (g.atJob i).2 ∈ s := hv.resolve_left (by omega)
      rw [← hearly _ hmem]
      exact ht.2.1 _ _ ((g.arc _ _).mpr (Or.inr ⟨hi, hu, by simp [h]⟩))
    · rw [← hearly _ hn]
      exact ht.2.1 _ _ ((g.arc _ _).mpr (Or.inr ⟨hi, hu, by simp [h]⟩)))
  have base : (g.row e).countP p = (s.filter fun v => g.mark e v).card + (g.cap - 1) := by
    have eq : ((range (g.n + 1)).filter fun v => p (g.probe e v)) =
        s.filter fun v => g.mark e v := by
      ext v
      have hvs : v ∈ s → v < g.n + 1 := fun h => mem_range.mp (hs h)
      cases h : g.mark e v <;> simp [p, probe, h, d]; grind
    rw [g.load, eq]
    simp [p, d, show 2 * e + 1 < 2 * g.rows by omega]
  have later (i : ℕ) (hi : e < i) (hi' : i < g.rows) : 2 * g.cap ≤ (g.row i).countP p := by
    have eq : ((range (g.n + 1)).filter fun v => p (g.probe i v)) = s := by
      ext v
      have hvs : v ∈ s → v < g.n + 1 := fun h => mem_range.mp (hs h)
      have := Bool.toNat_le (g.mark i v)
      simp [p, probe, d]
      grind
    rw [g.load, eq, ite_eq_left (by simp [p, d]; omega), ite_eq_left (by simp [p, d]; omega)]
    unfold cap
    omega
  have tail (l : ℕ) (hl : e + 1 ≤ l) (hl' : l ≤ g.rows) :
      (g.row e).countP p + (l - (e + 1)) * (2 * g.cap) ≤
        ((List.range l).flatMap g.row).countP p := by
    induction l, hl using Nat.le_induction with
    | base => simp [List.range_succ]
    | succ l hl ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.countP_append,
        show l + 1 - (e + 1) = l - (e + 1) + 1 by omega, Nat.succ_mul, ← add_assoc]
      exact Nat.add_le_add (ih (by omega)) (later l hl hl')
  have h := tail g.rows he le_rfl
  rw [base] at h
  rw [jobs, List.countP_append, show g.d - (2 * e + 1) =
    2 * (g.rows - (e + 1)) + 1 by unfold d; omega, Nat.succ_mul, mul_comm 2, mul_assoc] at bound
  omega

private theorem selected (h : MultipurposeFlowShopInTreeReleaseMakespanFeasible g.shop) :
    ∃ s ⊆ range (g.n + 1), g.k + 1 ≤ s.card ∧
      ∀ e < g.rows, (s.filter fun v => g.mark e v).card ≤ 1 := by
  obtain ⟨t, ht⟩ := g.extract h
  let s := (range (g.n + 1)).filter fun v => t v = g.d
  have hs : s ⊆ range (g.n + 1) := filter_subset _ _
  have hn : g.n ∈ s := by
    have h₁ := (ht.1 g.n (by have := g.long; omega)).1
    rw [g.vertex le_rfl] at h₁
    have h₂ := ht.2.1 g.n (g.n + 1) List.mem_cons_self
    have h₃ := (ht.1 _ g.long).2
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩
  have hk : g.k + 1 ≤ s.card := by
    let p (q : ℕ × ℕ) := decide (g.d ≤ q.1 ∧ q.2 ∉ s)
    have hlast := ht.2.2 p (g.d + 1) (g.d + 2) (by
      intro i hi hp
      obtain ⟨hd, hn'⟩ := of_decide_eq_true hp
      obtain ⟨hl, hu⟩ := ht.1 i hi
      refine ⟨?_, hu⟩
      by_contra! ht'
      have hi' := g.at_d hi (by omega)
      rw [g.vertex hi'] at hn'
      change i ∉ s at hn'
      exact hn' (mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩))
    have hnot : g.n + 1 ∉ s := fun h => lt_irrefl _ (mem_range.mp (hs h))
    simp only [jobs, List.countP_append, List.countP_replicate, List.countP_map, count_range,
      Function.comp_apply, p, decide_eq_true_eq, le_refl, true_and, hnot, not_false_eq_true,
      Nat.le_succ, ite_true, filter_notMem_eq_sdiff, card_sdiff_of_subset hs, card_range,
      show g.d + 2 - (g.d + 1) = 1 by omega, one_mul,
      pads, cap, spare] at hlast
    omega
  exact ⟨s, hs, hk, g.test s hs hk t ht (fun _ h => (mem_filter.mp h).2) hn⟩

-- Choose one selected vertex per row for its odd slot, taking the marked one if present.
private def dispatch (s : Finset ℕ) (c : ℕ → ℕ) (q : ℕ × ℕ) : ℕ :=
  if q.2 = g.n + 1 then q.1
  else if q.1 < g.d then
    if q.2 ∈ s then 2 * (q.1 / 2) + (if q.2 = c (q.1 / 2) then 1 else 0) else g.d
  else if q.2 ∈ s then g.d else g.d + 1

private theorem row_load (s : Finset ℕ) (hs : s ⊆ range (g.n + 1)) (hk : s.card = g.k + 1)
    (c : ℕ → ℕ) (e : ℕ) (he : e < g.rows) (hc : c e ∈ s) (t : ℕ) :
    (g.row e).countP (fun q => decide (g.dispatch s c q = t)) =
      if t = g.d then g.n - g.k else if t / 2 = e then g.cap else 0 := by
  have hm := g.cap_pos
  have hd : 2 * e + 1 < g.d := by unfold d; omega
  have probe_time (v : ℕ) (hv : v < g.n + 1) : g.dispatch s c (g.probe e v) =
      if v ∈ s then 2 * e + (if v = c e then 1 else 0) else g.d := by
    have := Bool.toNat_le (g.mark e v)
    simp only [dispatch, probe, ite_eq_right (ne_of_lt hv), ite_eq_left (show 2 * e +
      (g.mark e v).toNat < g.d by omega), show (2 * e + (g.mark e v).toNat) / 2 = e by omega]
  let V := (range (g.n + 1)).filter fun v => decide (g.dispatch s c (g.probe e v) = t)
  have hv (v) : v ∈ V ↔ v < g.n + 1 ∧
      (if v ∈ s then 2 * e + (if v = c e then 1 else 0) else g.d) = t := by
    simp only [V, mem_filter, mem_range, decide_eq_true_eq]
    exact and_congr_right fun h => by rw [probe_time v h]
  rw [g.load]
  change V.card + (if decide (g.dispatch s c (2 * e, g.n + 1) = t) then _ else _) + _ = _
  have fill (r : ℕ) : g.dispatch s c (r, g.n + 1) = r := by simp [dispatch]
  simp only [fill, decide_eq_true_eq]
  have hsub (v) (h : v ∈ s) := mem_range.mp (hs h)
  by_cases ht : t = g.d
  · have eq : V = range (g.n + 1) \ s := by
      ext v; rw [hv, mem_sdiff, mem_range]; split_ifs <;> grind
    rw [eq, card_sdiff_of_subset hs, card_range, hk, ite_eq_left ht]
    split_ifs <;> omega
  rw [ite_eq_right ht]
  by_cases h₀ : 2 * e = t
  · have eq : V = s.erase (c e) := by
      ext v; have := hsub v; rw [hv, mem_erase]; split_ifs <;> grind
    rw [eq, card_erase_of_mem hc, hk, ite_eq_left h₀, ite_eq_right (by omega),
      ite_eq_left (by omega), cap]
    omega
  by_cases h₁ : 2 * e + 1 = t
  · have eq : V = {c e} := by
      ext v; rw [hv, mem_singleton]; by_cases h : v = c e
      · subst v; simp [hsub _ hc, hc, h₁]
      · split_ifs <;> omega
    rw [eq, card_singleton, ite_eq_right h₀, ite_eq_left h₁, ite_eq_left (by omega)]
    omega
  have eq : V = ∅ := by
    ext v; rw [hv]; simp only [notMem_empty, iff_false]; split_ifs <;> omega
  rw [eq, card_empty, ite_eq_right h₀, ite_eq_right h₁, ite_eq_right (by omega)]

private theorem schedule (s : Finset ℕ) (hs : s ⊆ range (g.n + 1)) (hk : s.card = g.k + 1)
    (hn : g.n ∈ s) (htest : ∀ e < g.rows, (s.filter fun v => g.mark e v).card ≤ 1) :
    MultipurposeFlowShopInTreeReleaseMakespanFeasible g.shop := by
  have pick (e : ℕ) : ∃ v ∈ s, ∀ u ∈ s, e < g.rows → g.mark e u → u = v := by
    by_cases h : ∃ v ∈ s, g.mark e v
    · obtain ⟨v, hv, hm⟩ := h
      exact ⟨v, hv, fun u hu he hmu => card_le_one.mp (htest e he) _
        (mem_filter.mpr ⟨hu, hmu⟩) _ (mem_filter.mpr ⟨hv, hm⟩)⟩
    · exact ⟨g.n, hn, fun u hu _ hm => (h ⟨u, hu, hm⟩).elim⟩
  choose c hc hm using pick
  have hv (v : ℕ) (h : v ≤ g.n) : g.dispatch s c (g.d, v) = if v ∈ s then g.d else g.d + 1 := by
    simp [dispatch, show v ≠ g.n + 1 by omega]
  have hsize : g.k ≤ g.n := by have := card_le_card hs; rw [card_range, hk] at this; omega
  apply g.realize (g.dispatch s c)
  · intro q hq
    simp only [jobs, List.mem_append, List.mem_map, List.mem_range, List.mem_replicate,
      List.mem_flatMap] at hq
    rcases hq with ((⟨v, h, rfl⟩ | ⟨-, rfl⟩) | ⟨e, he, h⟩)
    · rw [hv _ (by omega)]; split <;> simp
    · simp [dispatch]
    have hr := g.row_dates h
    have hd : 2 * e + 1 < g.d := by unfold d; omega
    by_cases hl : q.2 = g.n + 1
    · rw [dispatch, ite_eq_left hl]; omega
    simp only [row, List.mem_append, List.mem_map, List.mem_replicate] at h
    rcases h with ((⟨v, -, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩)
    · have hmark := hm e v
      change v ≠ g.n + 1 at hl
      have := Bool.toNat_le (g.mark e v)
      simp only [probe, dispatch, ite_eq_right hl,
        show (2 * e + (g.mark e v).toNat) / 2 = e by omega]
      cases h : g.mark e v <;> simp only [h, Bool.toNat_true, Bool.toNat_false] at hmark ⊢ <;>
        split_ifs <;> grind
    · exact (hl rfl).elim
    · exact (hl rfl).elim
  · intro i j h
    have root : g.dispatch s c (g.atJob g.n) = g.d := by
      rw [g.vertex le_rfl, hv _ le_rfl, ite_eq_left hn]
    have last : g.dispatch s c (g.atJob (g.n + 1)) = g.d + 1 := by rw [g.terminal]; simp [dispatch]
    rcases (g.arc i j).mp h with ⟨rfl, rfl⟩ | ⟨hi, hd, hj⟩
    · rw [root, last]; omega
    have hle : (g.atJob i).2 ≤ g.n + 1 := by
      have hq : g.atJob i ∈ g.jobs := by
        rw [atJob, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
      simp only [jobs, row, List.mem_append, List.mem_map, List.mem_range, List.mem_replicate,
        List.mem_flatMap, probe] at hq
      grind
    split at hj
    · rename_i hlt
      rw [hj, g.vertex hlt.le, hv _ hlt.le, dispatch, ite_eq_right (by omega), ite_eq_left hd]
      split_ifs <;> unfold d at * <;> omega
    · have hi' : g.dispatch s c (g.atJob i) < g.d := by
        by_cases hlabel : (g.atJob i).2 = g.n + 1
        · rw [dispatch, ite_eq_left hlabel]; exact hd
        have hmem : (g.atJob i).2 ∈ s := by rwa [show (g.atJob i).2 = g.n by omega]
        rw [dispatch, ite_eq_right hlabel, ite_eq_left hd, ite_eq_left hmem]
        unfold d at hd ⊢
        split <;> omega
      rcases hj with rfl | rfl <;> omega
  · intro t
    let p (q : ℕ × ℕ) := decide (g.dispatch s c q = t)
    have tail (l : ℕ) (hl : l ≤ g.rows) : ((List.range l).flatMap g.row).countP p =
        if t = g.d then l * (g.n - g.k) else if t / 2 < l then g.cap else 0 := by
      induction l with
      | zero => simp
      | succ l ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.countP_append,
          ih (by omega), g.row_load s hs hk c l hl (hc l) t, Nat.succ_mul]
        split_ifs <;> omega
    change g.jobs.countP p ≤ g.cap
    rw [jobs, List.countP_append, tail g.rows le_rfl, List.countP_append, List.countP_map,
      count_range, List.countP_replicate]
    have head : ((range (g.n + 1)).filter fun v => (p ∘ (g.d, ·)) v) =
        if t = g.d then s else if t = g.d + 1 then range (g.n + 1) \ s else ∅ := by
      ext v
      by_cases h : v < g.n + 1
      · simp only [mem_filter, mem_range, Function.comp_apply, p, hv v (by omega),
          decide_eq_true_eq]
        split_ifs <;> grind
      · have : v ∉ s := fun h' => h (mem_range.mp (hs h'))
        split_ifs <;> simp [h, this]
    have pad : g.dispatch s c (g.d + 1, g.n + 1) = g.d + 1 := by simp [dispatch]
    rw [head]
    simp only [p, pad, decide_eq_true_eq]
    have hmul := Nat.mul_le_mul_left g.rows (show g.n - g.k ≤ g.n + 1 by omega)
    split_ifs <;> simp only [card_sdiff_of_subset hs, card_range, hk, card_empty, cap, pads, spare]
      <;> unfold d at * <;> omega

end Board

private abbrev Bits := List Bool

private def mask (n v : ℕ) := (pairs n).map fun a => decide (v = a.1 ∨ v = a.2)

private def onGraph (k n : ℕ) (bs : Bits) : Board :=
  ⟨n, k, bs.length, fun e v => bs.getD e false && (mask n v).getD e false⟩

private theorem marked {n e i j : ℕ} {bs : Bits} (hl : bs.length = (pairs n).length)
    (he : e < (pairs n).length) (hp : (pairs n)[e] = (i, j)) (k v : ℕ) :
    (onGraph k n bs).mark e v ↔ adjBits n bs i j ∧ (v = i ∨ v = j) := by
  have hij := mem_pairs.mp (hp ▸ List.getElem_mem (l := pairs n) he : (i, j) ∈ pairs n)
  have hi : (pairs n).idxOf (i, j) = e := by rw [← hp, (pairs_nodup n).idxOf_getElem]
  have hm : (mask n v).getD e false = decide (v = i ∨ v = j) := by
    rw [List.getD_eq_getElem _ _ (show e < (mask n v).length by simp [mask, he])]
    simp only [mask, List.getElem_map, hp]
  simp only [onGraph, List.getD_eq_getElem _ _ (show e < bs.length by omega), hm,
    Bool.and_eq_true, decide_eq_true_eq, adjBits_eq_getElem hl hij.1 hij.2, hi]

private theorem graph_iff (k n : ℕ) (bs : Bits) (hl : bs.length = (pairs n).length) :
    MultipurposeFlowShopInTreeReleaseMakespanFeasible (onGraph k n bs).shop ↔
      ∃ s, (toGraph n bs).IsNIndepSet k s := by
  constructor
  · intro h
    obtain ⟨s, hs, hk, ht⟩ := (onGraph k n bs).selected h
    change k + 1 ≤ s.card at hk
    have hb : ∀ u ∈ s.erase n, u < n := by
      intro u hu
      obtain ⟨hne, hu⟩ := mem_erase.mp hu
      exact lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp (hs hu))) hne
    obtain ⟨a, ha, hcard⟩ := exists_subset_card_eq (s := (s.erase n).attachFin hb)
      (n := k) (by rw [card_attachFin, card_erase_eq_ite]; split <;> omega)
    have mem {v : Fin n} (hv : v ∈ a) : v.val ∈ s :=
      (mem_erase.mp ((mem_attachFin hb).mp (ha hv))).2
    have sep (u v : Fin n) (hu : u ∈ a) (hv : v ∈ a) (huv : u.val < v.val)
        (hadj : (toGraph n bs).Adj u v) : False := by
      let e := (pairs n).idxOf (u.val, v.val)
      have he : e < (pairs n).length := List.idxOf_lt_length_of_mem (mem_pairs.mpr ⟨huv, v.isLt⟩)
      have hm := marked hl he (List.getElem_idxOf he) k
      have hrow : e < (onGraph k n bs).rows := by change e < bs.length; omega
      have eq := card_le_one.mp (ht e hrow) _ (mem_filter.mpr ⟨mem hu,
        (hm u.val).mpr ⟨hadj.2, Or.inl rfl⟩⟩) _ (mem_filter.mpr ⟨mem hv,
          (hm v.val).mpr ⟨hadj.2, Or.inr rfl⟩⟩)
      exact huv.ne eq
    refine ⟨a, ?_, hcard⟩
    intro u hu v hv hne hadj
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact sep u v hu hv hlt hadj
    · exact sep v u hv hu hgt hadj.symm
  · rintro ⟨a, ha⟩
    let s := insert n (a.image Fin.val)
    have mem {v : ℕ} (hv : v < n) : v ∈ s ↔ (⟨v, hv⟩ : Fin n) ∈ a := by
      rw [show s = insert n (a.image Fin.val) by rfl, mem_insert, or_iff_right hv.ne, mem_image]
      constructor
      · rintro ⟨x, hx, he⟩
        exact (show x = ⟨v, hv⟩ from Fin.ext he) ▸ hx
      · exact fun h => ⟨_, h, rfl⟩
    apply (onGraph k n bs).schedule s _ _ (mem_insert_self _ _)
    · intro e he
      change e < bs.length at he
      rw [hl] at he
      obtain ⟨i, j, hp⟩ : ∃ i j, (pairs n)[e] = (i, j) := ⟨_, _, rfl⟩
      have hij := mem_pairs.mp (hp ▸ List.getElem_mem (l := pairs n) he : (i, j) ∈ pairs n)
      have hi := hij.1.trans hij.2
      have hd (hadj : adjBits n bs i j) (his : i ∈ s) (hjs : j ∈ s) : False :=
        ha.isIndepSet ((mem hi).mp his) ((mem hij.2).mp hjs)
          (by simp [hij.1.ne]) ⟨by simp [hij.1.ne], hadj⟩
      rw [card_le_one]
      simp only [mem_filter, marked hl he hp]
      grind
    · intro v hv
      change v ∈ range (n + 1)
      rcases mem_insert.mp hv with rfl | hv
      · simp
      obtain ⟨u, -, rfl⟩ := mem_image.mp hv
      exact mem_range.mpr (by omega)
    · have hn : n ∉ a.image Fin.val := by
        rintro h; obtain ⟨u, _, hu⟩ := mem_image.mp h; omega
      unfold s
      rw [card_insert_of_notMem hn, card_image_of_injective _ Fin.val_injective, ha.card_eq]
      rfl

/-! ### Computing the output on bit strings -/

open ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan FrameMap
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap bitEncode_cons)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyEncode)

-- A loop bound is the length of a polynomial-time output, not merely a binary number.
private def Counter (n : Bits → ℕ) := ∃ w : Bits → Bits, IsPolyTime w ∧ ∀ x, (w x).length = n x

namespace Counter

variable {n m : Bits → ℕ}

private theorem size {w : Bits → Bits} (h : IsPolyTime w) : Counter fun x => (w x).length :=
  ⟨w, h, fun _ => rfl⟩

private theorem fixed (i : ℕ) : Counter fun _ => i :=
  ⟨_, polyConst (List.replicate i false), fun _ => List.length_replicate⟩

private theorem next (hn : Counter n) : Counter fun s => n (afterFrame s) := by
  obtain ⟨w, hw, he⟩ := hn
  exact ⟨_, polyAfterFrame.comp hw, fun s => he (afterFrame s)⟩

private theorem add (hn : Counter n) (hm : Counter m) : Counter fun x => n x + m x := by
  obtain ⟨_, ha, ea⟩ := hn
  obtain ⟨_, hb, eb⟩ := hm
  exact ⟨_, polyAppend ha hb, fun x => by rw [List.length_append, ea, eb]⟩

private theorem pred (hn : Counter n) : Counter fun x => n x - 1 := by
  obtain ⟨_, hw, he⟩ := hn
  exact ⟨_, hw.comp polyTail, fun x => by simp [he]⟩

private theorem zeros (hn : Counter n) : IsPolyTime fun x => List.replicate (n x) false := by
  obtain ⟨_, hw, he⟩ := hn
  simpa only [Function.comp_def, Polynomial.eval_X, he] using hw.comp (polySize Polynomial.X)

private theorem mul (hn : Counter n) (hm : Counter m) : Counter fun x => n x * m x := by
  obtain ⟨w, hw, he⟩ := hm
  refine ⟨_, polyFlatMapRange (f := fun x _ => w x) hn.zeros (polyAfterFrame.comp hw), ?_⟩
  intro x
  simp [List.length_flatMap, he, List.map_const', List.sum_replicate]

private theorem binary (hn : Counter n) : IsPolyTime fun x => encodeNat (n x) := by
  obtain ⟨_, hw, he⟩ := hn
  have h (p : Bits) : firstFrame (delimit p) = p := by simpa using firstFrame_delimit p []
  simpa only [Function.comp_def, he, h] using
    (hw.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame

private theorem get {x : Bits → Bits} (hn : Counter n) (hx : IsPolyTime x) :
    IsPolyTime fun s => (x s).getD (n s) false := by
  convert polyHead (polyFrameAt hn.binary (hx.comp polyEncode)) using 2 with s
  change _ = (frameAt (encodeNat (n s))
    ((((x s).map fun b => [b]).map delimit).flatten)).headD false
  rw [frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (x s)[n s]? <;> rfl

end Counter

-- Enumerate each row in reverse column order, as in Karp's pair-bit encoding.
private theorem mask_eq (n v : ℕ) : mask n v =
    (List.range n).flatMap fun i => (List.range n).flatMap fun j =>
      if i + j + 1 < n then [decide (v = i ∨ v + j + 1 = n)] else [] := by
  have rev : (List.range n).reverse = (List.range n).map (n - 1 - ·) := by
    rw [List.range_eq_range', List.reverse_range', Nat.zero_add, ← List.range_eq_range']
  simp only [mask, pairs, rev, List.map_flatMap, List.map_map]
  congr 1
  funext i
  generalize List.range n = l
  induction l with
  | nil => rfl
  | cons j js ih =>
    rw [List.map_cons, List.filter_cons, List.flatMap_cons]
    by_cases h : i + j + 1 < n
    · have he : v = n - 1 - j ↔ v + j + 1 = n := by omega
      simp only [h, show i < n - 1 - j by omega, decide_true, ite_true, List.map_cons, ih,
        Function.comp_apply, he, List.singleton_append]
    · simp only [h, show ¬i < n - 1 - j by omega, decide_false, Bool.false_eq_true, ite_false,
        List.nil_append, ih]

private theorem polyMask {n v : Bits → ℕ} (hn : Counter n) (hv : Counter v) :
    IsPolyTime fun s => mask (n s) (v s) := by
  simp only [mask_eq]
  apply polyFlatMapRange hn.zeros
  apply polyFlatMapRange hn.next.zeros
  have hi := (Counter.size polyFirstFrame).next
  have hj := Counter.size polyFirstFrame
  have test := polyNatLt ((hi.add hj).add (Counter.fixed 1)).binary hn.next.next.binary
  have first := polyNatEq hv.next.next.binary hi.binary
  have second := polyNatEq ((hv.next.next.add hj).add (Counter.fixed 1)).binary hn.next.next.binary
  simpa using
    polyIte test ((IsPolyTime.combine Bool.or first second).comp isPolyTime_singleton)
      (polyConst [])

-- Reframe the leading unary field while copying the following bits unchanged.
private def reframe := scan (fun pre b => (pre && b,
  if pre && b then [true, false] else [b])) (fun _ => []) true

private theorem reframe_eq (k : ℕ) (w : Bits) : reframe (List.replicate k true ++ false :: w) =
    delimit (List.replicate k false) ++ w := by
  induction k with
  | zero =>
    change false :: scan _ _ false w = false :: w
    congr 1
    induction w <;> simp_all [scan]
  | succ k ih =>
    rw [List.replicate_succ, List.replicate_succ]
    exact congrArg (fun t => true :: false :: t) ih

private def input (x : Bits) :=
  let y := reframe x
  let z := reframe (afterFrame y)
  onGraph (firstFrame y).length (firstFrame z).length (afterFrame z)

private theorem input_eq (k n : ℕ) (bs : Bits) : input (encodeKG k n bs) = onGraph k n bs := by
  simp only [input, encodeKG, reframe_eq, firstFrame_delimit, afterFrame_delimit,
    List.length_replicate]

private theorem fields : Counter (fun x => (input x).n) ∧ Counter (fun x => (input x).k) ∧
    IsPolyTime (fun x => afterFrame (reframe (afterFrame (reframe x)))) := by
  have hr : IsPolyTime reframe := polyScan _ _ _
  have hz := (hr.comp polyAfterFrame).comp hr
  exact ⟨Counter.size (hz.comp polyFirstFrame), Counter.size (hr.comp polyFirstFrame),
    hz.comp polyAfterFrame⟩

private theorem copies {n : Bits → ℕ} {q : Bits → ℕ × ℕ} (hn : Counter n)
    (hq : IsPolyTime fun x => bitEncode (q x)) :
    IsPolyTime fun x => (List.replicate (n x) (q x)).flatMap fun a => delimit (bitEncode a) := by
  have eq (x : Bits) : List.replicate (n x) (q x) = (List.range (n x)).map fun _ => q x := by
    rw [List.map_const', List.length_range]
  simp only [eq, List.flatMap_map]
  exact polyFlatMapRange (f := fun x _ => delimit (bitEncode (q x))) hn.zeros
    ((polyAfterFrame.comp hq).comp polyDelimit)

private theorem polyJobs : IsPolyTime fun x => bitEncode (input x).jobs := by
  obtain ⟨hn, hk, hb⟩ := fields
  have hr : Counter (fun x => (input x).rows) := Counter.size hb
  have hN := hn.add (Counter.fixed 1)
  have hd := (Counter.fixed 2).mul hr
  have hsp := ((hr.mul hN).add hn).add (Counter.fixed 2)
  have hpad := ((hr.mul hN).add (Counter.fixed 2)).add ((Counter.fixed 2).mul hk)
  have he := (Counter.fixed 2).mul (Counter.size polyFirstFrame)
  simp only [Board.jobs, bitEncode_eq_flatMap, List.flatMap_append, List.flatMap_map,
    List.flatMap_assoc, Board.row]
  apply polyAppend
  · apply polyAppend
    · apply polyFlatMapRange hN.zeros
      exact (polyPack hd.next.binary (Counter.size polyFirstFrame).binary).comp polyDelimit
    · apply copies hpad
      exact polyPack (hd.add (Counter.fixed 1)).binary hN.binary
  · apply polyFlatMapRange hr.zeros
    apply polyAppend
    · apply polyAppend
      · apply polyFlatMapRange hN.next.zeros
        have hv := Counter.size polyFirstFrame
        have hi := hv.next
        have hm := IsPolyTime.combine Bool.and
          (hi.get ((polyAfterFrame.comp polyAfterFrame).comp hb))
          (hi.get (polyMask hn.next.next hv))
        have ht : Counter fun s => ((input (afterFrame (afterFrame s))).mark
            (firstFrame (afterFrame s)).length (firstFrame s).length).toNat := by
          refine ⟨_, polyIte hm (polyConst [false]) (polyConst []), fun s => ?_⟩
          change (if (input _).mark _ _ then [false] else ([] : Bits)).length =
            ((input (afterFrame (afterFrame s))).mark (firstFrame (afterFrame s)).length
              (firstFrame s).length).toNat
          cases (input (afterFrame (afterFrame s))).mark (firstFrame (afterFrame s)).length
            (firstFrame s).length <;> rfl
        exact (polyPack (he.next.add ht).binary hv.binary).comp polyDelimit
      · apply copies hsp.next
        exact polyPack he.binary hN.next.binary
    · apply copies (hsp.add hk).pred.next
      exact polyPack (he.add (Counter.fixed 1)).binary hN.next.binary

private theorem payload (x : Bits) (j : ℕ) :
    firstFrame (frameAt (encodeNat j) (bitEncode (input x).jobs)) =
        encodeNat ((input x).atJob j).1 ∧
    afterFrame (frameAt (encodeNat j) (bitEncode (input x).jobs)) =
        encodeNat ((input x).atJob j).2 := by
  have eq : frameAt (encodeNat j) (bitEncode (input x).jobs) =
      (((input x).jobs[j]?).map bitEncode).getD [] := by
    change frameAt _ ((((input x).jobs.map bitEncode).map delimit).flatten) = _
    rw [frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  simp only [eq, Board.atJob, List.getD_eq_getElem?_getD]
  cases (input x).jobs[j]? with
  | none => exact ⟨rfl, rfl⟩
  | some q => exact ⟨firstFrame_delimit (encodeNat q.1) (encodeNat q.2),
      afterFrame_delimit (encodeNat q.1) (encodeNat q.2)⟩

private theorem jobCount : Counter fun x => (input x).jobs.length := by
  have h : IsPolyTime frameMarks := polyScan _ _ _
  refine ⟨_, polyJobs.comp h, fun x => ?_⟩
  change (frameMarks ((((input x).jobs.map bitEncode).map delimit).flatten)).length = _
  rw [frameMarks_frames, List.length_replicate, List.length_map]

private theorem polyOutput : IsPolyTime fun x => bitEncode (input x).shop := by
  obtain ⟨hn, hk, hb⟩ := fields
  have hr : Counter (fun x => (input x).rows) := Counter.size hb
  have hd := (Counter.fixed 2).mul hr
  have hN := hn.add (Counter.fixed 1)
  have hc := (((hr.mul hN).add hn).add (Counter.fixed 2)).add hk
  have hj := (Counter.size polyFirstFrame).binary
  have ht := polyFrameAt hj (polyAfterFrame.comp polyJobs)
  have hf := ht.comp polyFirstFrame
  have hs := ht.comp polyAfterFrame
  simp only [Function.comp_def, (payload _ _).1, (payload _ _).2] at hf hs
  have hrel : IsPolyTime fun x => bitEncode ((input x).jobs.map Prod.fst) := by
    have eq (x : Bits) : (List.range (input x).jobs.length).map (input x).atJob =
        (input x).jobs := EmitClique.map_getD_range _ _
    conv => arg 1; ext x; rw [← eq x, bitEncode_eq_flatMap, List.flatMap_map, List.flatMap_map]
    apply polyFlatMapRange jobCount.zeros
    exact hf.comp polyDelimit
  have ha : IsPolyTime fun x => bitEncode (input x).arcs := by
    simp only [Board.arcs, bitEncode_cons]
    simp only [bitEncode_eq_flatMap, List.flatMap_assoc]
    apply polyAppend ((polyPack hn.binary hN.binary).comp polyDelimit)
    apply polyFlatMapRange jobCount.zeros
    have hr' := polyNatLt hf hd.next.binary
    have hv' := polyNatLt hs hn.next.binary
    have one := (polyPack hj hs).comp polyDelimit
    have two := polyAppend ((polyPack hj hn.next.binary).comp polyDelimit)
      ((polyPack hj hN.next.binary).comp polyDelimit)
    simp only [Board.links, apply_ite (List.flatMap _), List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    have h := polyIte hr' (polyIte hv' one two) (polyConst [])
    simp only [decode_encodeNat, decide_eq_true_eq] at h
    exact h
  have stage : IsPolyTime fun x => bitEncode [List.range (input x).cap] := by
    simp only [bitEncode_eq_flatMap, List.flatMap_singleton]
    refine IsPolyTime.comp (f := fun x => (List.range (input x).cap).flatMap
      (fun a => delimit (bitEncode a))) ?_ polyDelimit
    apply polyFlatMapRange hc.zeros
    exact hj.comp polyDelimit
  exact polyPack hc.binary (polyPack stage (polyPack hrel (polyPack ha
    (hd.add (Counter.fixed 2)).binary)))

-- The SAT reduction always supplies exactly one bit per pair, including for malformed SAT.
private theorem correct (k n : ℕ) (bs : Bits) (hl : bs.length = (pairs n).length) :
    indSetDec (encodeKG k n bs) = multipurposeFlowShopInTreeReleaseMakespanDec
      (bitEncode (input (encodeKG k n bs)).shop) := by
  rw [Bool.eq_iff_iff, indSetDec, kgDec_encodeKG_eq_true, input_eq]
  simp only [multipurposeFlowShopInTreeReleaseMakespanDec, bitDecode_bitEncode,
    decide_eq_true_eq, Board.wellFormed, graph_iff k n bs hl, hl, true_and]

/-- **One-stage reduction from SAT.** A polynomial-time map sends every bit string to the
encoding of a well-formed shop with a positive deadline and exactly one stage, listing all
machines in order. The shop is feasible exactly when SAT accepts the input. -/
public theorem exists_singleStage_reduction :
    ∃ f : List Bool → MultipurposeFlowShopInTreeReleaseMakespanInstance,
      IsPolyTime (fun x => bitEncode (f x)) ∧
      (∀ x, WellFormed (f x) ∧ (f x).2.1 = [List.range (f x).1] ∧ 0 < (f x).2.2.2.2) ∧
      ∀ x, Cslib.CookLevin.satDec x = multipurposeFlowShopInTreeReleaseMakespanDec
        (bitEncode (f x)) := by
  refine ⟨fun x => (input (flipKG (reduceClique x))).shop,
    (isPolyTime_reduceClique.comp isPolyTime_flipKG).comp polyOutput,
    fun x => ⟨Board.wellFormed _, rfl, Nat.succ_pos _⟩, fun x => ?_⟩
  rw [satDec_eq_cliqueDec_reduceClique, cliqueDec_eq_indSetDec_flipKG]
  simp only [reduceClique]
  cases Cslib.CookLevin.decodeCNF x with
  | none =>
    simp only [noKG, flipKG, decodeKG_encodeKG, List.map_nil]
    exact correct 1 0 [] rfl
  | some φ =>
    simp only [toClique, flipKG, decodeKG_encodeKG]
    exact correct _ _ _ (by simp [cliqueBits])

/-- **SAT reduces to `FMPM|intree; r_i; p_ij = 1|C_max`.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker (2007), Chapter 10 and Table 5.3; Brucker, Garey
and Johnson (1977); Brucker and Knust, *Complexity results for scheduling problems*. -/
public theorem satDec_polyManyOneRed_multipurposeFlowShopInTreeReleaseMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multipurposeFlowShopInTreeReleaseMakespanDec := by
  obtain ⟨f, hf, -, h⟩ := exists_singleStage_reduction
  exact ⟨fun x => bitEncode (f x), hf, h⟩

end MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopInTreeReleaseMakespan
