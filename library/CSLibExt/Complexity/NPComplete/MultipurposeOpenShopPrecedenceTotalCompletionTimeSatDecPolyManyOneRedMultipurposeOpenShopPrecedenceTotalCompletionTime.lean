/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopPrecedenceTotalCompletionTimeDefs
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Enum
import Mathlib.Data.List.Intervals
import Mathlib.Data.List.ProdSigma

/-!
# SAT reduces to `OMPM|prec; p_ij = 1|ΣC_i`

We use a three-batch reduction from CLIQUE.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopPrecedenceTotalCompletionTime

open Finset BitstringEncoding ComplexityTheory
open MultipurposeFlowShopPrecedenceMakespan
open MultipurposeOpenShopPrecedenceMakespan (IsMPMOpenShopPrecedenceSchedule)
open DensestKSubgraph (DensestKSubgraphFeasible DensestKSubgraphInstance)

private abbrev Shop := MultipurposeFlowShopPrecedenceMakespanInstance
private abbrev Arcs := List (ℕ × ℕ)

private def shop (m : ℕ) (p : Arcs) : Shop :=
  (m, [List.range m], List.replicate (3 * m) [1], p, 6 * m)

-- The first batch X and the first two batches Y.
private def Packed (m : ℕ) (p : Arcs) : Prop :=
  ∃ X Y : Finset ℕ, X ⊆ Y ∧ Y ⊆ range (3 * m) ∧ X.card = m ∧ Y.card = 2 * m ∧
    ∀ i j, (i, j) ∈ p → i ∈ Y ∧ j ∉ X ∧ (j ∈ Y → i ∈ X)

-- Relative to completion at time 3, X and Y count the savings, and t i - 2 the overrun.
private theorem cost (m : ℕ) (t : ℕ → ℕ) :
    (∑ i ∈ range (3 * m), (t i + 1)) + #{i ∈ range (3 * m) | t i < 1} +
      #{i ∈ range (3 * m) | t i < 2} = 9 * m + ∑ i ∈ range (3 * m), (t i - 2) := by
  have h (i : ℕ) : t i + 1 + (if t i < 1 then 1 else 0) + (if t i < 2 then 1 else 0) =
      3 + (t i - 2) := by split_ifs <;> omega
  have e := sum_congr (s₁ := range (3 * m)) rfl (fun i _ => h i)
  simp only [sum_add_distrib, sum_boole, Nat.cast_id, sum_const, smul_eq_mul, card_range] at e ⊢
  omega

private theorem one_stage {n : ℕ} (σ : Fin n → Fin 1 → ℕ) (i : Fin n) :
    completionTime (fun _ _ => 1) σ i = σ i 0 + 1 := by
  rw [completionTime, univ_unique, sup_singleton]
  rfl

private theorem feasible_shop (m : ℕ) (p : Arcs) :
    MultipurposeOpenShopPrecedenceTotalCompletionTimeFeasible (shop m p) ↔
      ∃ σ : Fin (3 * m) → Fin 1 → ℕ, ∃ a : Fin (3 * m) → Fin 1 → Fin m,
        IsMPMOpenShopPrecedenceSchedule m [List.range m] p σ a ∧
          ∑ i, completionTime (fun _ _ => 1) σ i ≤ 6 * m := by
  let P (n : ℕ) := ∃ σ : Fin n → Fin 1 → ℕ, ∃ a : Fin n → Fin 1 → Fin m,
    IsMPMOpenShopPrecedenceSchedule m [List.range m] p σ a ∧
      ∑ i, completionTime (fun _ _ => 1) σ i ≤ 6 * m
  change P (List.replicate (3 * m) [(1 : ℕ)]).length ↔ P (3 * m)
  rw [List.length_replicate]

private theorem packed_of_feasible {m : ℕ} {p : Arcs}
    (hp : PrecedenceWellFormed (3 * m) p)
    (hf : MultipurposeOpenShopPrecedenceTotalCompletionTimeFeasible (shop m p)) : Packed m p := by
  rw [feasible_shop] at hf
  obtain ⟨σ, a, ⟨⟨_, _, hdis⟩, hprec⟩, hcost⟩ := hf
  let t (i : ℕ) := if h : i < 3 * m then σ ⟨i, h⟩ 0 else 0
  let machine (i : ℕ) := if h : i < 3 * m then (a ⟨i, h⟩ 0).val else 0
  let X := {i ∈ range (3 * m) | t i < 1}
  let Y := {i ∈ range (3 * m) | t i < 2}
  have hXY : X ⊆ Y := fun i hi => mem_filter.mpr
    ⟨(mem_filter.mp hi).1, lt_trans (mem_filter.mp hi).2 (by decide)⟩
  have hY : Y ⊆ range (3 * m) := filter_subset _ _
  have cap (S : Finset ℕ) (hs : S ⊆ range (3 * m)) (u : ℕ) (hu : ∀ i ∈ S, t i = u) :
      S.card ≤ m := by
    rw [← card_range m]
    apply card_le_card_of_injOn machine
    · intro i hi
      have hi' := mem_range.mp (hs hi)
      exact mem_range.mpr (by simp only [machine, dite_eq_left hi']; exact Fin.isLt _)
    intro i hi j hj he
    have hi' := mem_range.mp (hs hi)
    have hj' := mem_range.mp (hs hj)
    have ht := (hu i hi).trans (hu j hj).symm
    simp only [machine, t, dite_eq_left hi', dite_eq_left hj'] at he ht
    by_contra hn
    have hd := hdis ⟨i, hi'⟩ 0 ⟨j, hj'⟩ 0 (fun e => hn (congrArg (fun q => q.1.val) e))
      (Fin.ext he)
    rw [ht] at hd
    exact disjoint_left.mp hd (mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self _⟩)
      (mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self _⟩)
  have hx := cap X (hXY.trans hY) 0 fun _ hi => Nat.eq_zero_of_le_zero
    (Nat.le_of_lt_succ (mem_filter.mp hi).2)
  have hy := cap (Y \ X) (sdiff_subset.trans hY) 1 (by
    intro i hi
    obtain ⟨hiy, hix⟩ := mem_sdiff.mp hi
    obtain ⟨hit, hi2⟩ := mem_filter.mp hiy
    have hi1 : ¬ t i < 1 := fun h => hix (mem_filter.mpr ⟨hit, h⟩)
    omega)
  rw [card_sdiff_of_subset hXY] at hy
  have hc : ∑ i ∈ range (3 * m), (t i + 1) ≤ 6 * m := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [one_stage, t, dite_eq_left (Fin.isLt _)] using hcost
  have eq := cost m t
  change _ + X.card + Y.card = _ at eq
  have hz : ∑ i ∈ range (3 * m), (t i - 2) = 0 := by omega
  have ht (i : ℕ) (hi : i < 3 * m) : t i ≤ 2 :=
    Nat.sub_eq_zero_iff_le.mp (sum_eq_zero_iff.mp hz i (mem_range.mpr hi))
  refine ⟨X, Y, hXY, hY, by omega, by omega, ?_⟩
  intro i j hij
  obtain ⟨hi, hj⟩ := hp.1 _ hij
  have hlt : t i + 1 ≤ t j := by
    simp only [t, dite_eq_left hi, dite_eq_left hj]
    rw [← one_stage σ ⟨i, hi⟩]
    exact hprec ⟨i, hi⟩ ⟨j, hj⟩ hij 0
  have := ht j hj
  simp only [X, Y, mem_filter, mem_range, hi, hj, true_and]
  omega

private theorem feasible_of_packed {m : ℕ} {p : Arcs} (h : Packed m p) :
    MultipurposeOpenShopPrecedenceTotalCompletionTimeFeasible (shop m p) := by
  obtain ⟨X, Y, hXY, hY, hx, hy, hp⟩ := h
  let t (i : ℕ) := if i ∈ X then 0 else if i ∈ Y then 1 else 2
  have h1 (i : ℕ) : t i < 1 ↔ i ∈ X := by unfold t; split_ifs <;> simp [*]
  have h2 (i : ℕ) : t i < 2 ↔ i ∈ Y := by
    by_cases hi : i ∈ X
    · simp [t, hi, hXY hi]
    · by_cases hj : i ∈ Y <;> simp [t, hi, hj]
  have h3 (i : ℕ) : t i ≤ 2 := by unfold t; split_ifs <;> decide
  let slot (u : ℕ) := {i ∈ range (3 * m) | t i = u}
  have cap (u : ℕ) : (slot u).card ≤ m := by
    by_cases hu : u = 0
    · refine (card_le_card (t := X) ?_).trans hx.le
      intro i hi
      exact (h1 i).mp (by rw [(mem_filter.mp hi).2, hu]; decide)
    by_cases hv : u = 1
    · refine (card_le_card (t := Y \ X) ?_).trans (by rw [card_sdiff_of_subset hXY]; omega)
      intro i hi
      rw [mem_sdiff, ← h1, ← h2, (mem_filter.mp hi).2, hv]
      decide
    · refine (card_le_card (t := range (3 * m) \ Y) ?_).trans (by
        rw [card_sdiff_of_subset hY, card_range]; omega)
      intro i hi
      exact mem_sdiff.mpr ⟨(mem_filter.mp hi).1, fun hiy => by
        have := (h2 i).mpr hiy
        rw [(mem_filter.mp hi).2] at this
        omega⟩
  have he (u : ℕ) : Nonempty (↥(slot u) ↪ Fin m) :=
    Function.Embedding.nonempty_of_card_le (by simpa using cap u)
  let em (u : ℕ) := Classical.choice (he u)
  let a (i : Fin (3 * m)) := em (t i) ⟨i, mem_filter.mpr ⟨mem_range.mpr i.isLt, rfl⟩⟩
  have inj (i j : Fin (3 * m)) (ht : t i = t j) (ha : a i = a j) : i = j := by
    have aux (u : ℕ) (hi : t i = u) :
        a i = em u ⟨i, mem_filter.mpr ⟨mem_range.mpr i.isLt, hi⟩⟩ := by subst u; rfl
    rw [aux _ ht] at ha
    exact Fin.ext (congrArg Subtype.val ((em (t j)).injective ha))
  rw [feasible_shop]
  refine ⟨fun i _ => t i, fun i _ => a i, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro i (s : Fin 1)
    obtain rfl := Subsingleton.elim s (0 : Fin 1)
    exact List.mem_range.mpr (a i).isLt
  · intro _ (s : Fin 1) (s' : Fin 1) hn
    exact (hn (Subsingleton.elim s s')).elim
  · intro i (s : Fin 1) j (s' : Fin 1) hn ha
    apply disjoint_left.mpr
    intro x hx' hx''
    simp only [mem_Ico] at hx' hx''
    exact hn (Prod.ext (inj i j (by omega) ha) (Subsingleton.elim s s'))
  · intro i j hij s
    obtain ⟨hi, hj, hij'⟩ := hp i j hij
    change completionTime (fun _ _ => 1) (fun (i : Fin (3 * m)) (_ : Fin 1) => t i) i ≤ t j
    rw [one_stage]
    rw [← h2] at hi
    rw [← h1] at hj
    rw [← h2, ← h1] at hij'
    omega
  · simp only [one_stage]
    rw [Fin.sum_univ_eq_sum_range (fun i => t i + 1)]
    have e := cost m t
    simp only [h1, h2, filter_mem_eq_inter, inter_eq_right.mpr (hXY.trans hY),
      inter_eq_right.mpr hY, hx, hy, Nat.sub_eq_zero_of_le (h3 _), sum_const_zero] at e
    omega

-- On m machines, ask for k of the n vertices inducing at least r edges from es.
private structure Gadget where
  m : ℕ
  n : ℕ
  es : Arcs
  k : ℕ
  r : ℕ

namespace Gadget

variable (g : Gadget)

-- Jobs [0,n) are vertices and [n,d) are edges. The three padding blocks start at d, a, b.
private def d := g.n + g.es.length
private def a := g.d + (g.m - g.k)
private def b := 2 * g.m + g.es.length - g.r
private def job (e : ℕ × ℕ) := g.n + g.es.idxOf e

private def arcs : Arcs :=
  (g.es.zipIdx.flatMap fun q => [(q.1.1, g.n + q.2), (q.1.2, g.n + q.2)]) ++
    (List.Ico g.d g.a ×ˢ List.Ico g.a (3 * g.m)) ++
    (List.Ico g.a g.b ×ˢ List.Ico g.b (3 * g.m))

private def Padding (i j : ℕ) : Prop :=
  (g.d ≤ i ∧ i < g.a) ∧ (g.a ≤ j ∧ j < 3 * g.m) ∨
  (g.a ≤ i ∧ i < g.b) ∧ (g.b ≤ j ∧ j < 3 * g.m)

private structure Valid : Prop where
  graph : DensestKSubgraph.WellFormed (g.n, g.es, g.k, g.r)
  space : g.n + g.es.length < g.m
  vertices : g.k ≤ g.n
  edges : g.r ≤ g.es.length

variable {g}

private theorem bounds (h : g.Valid) : g.d < g.a ∧ g.a < g.b ∧ g.b < 3 * g.m := by
  obtain ⟨_, hs, hk, hr⟩ := h
  unfold a b d
  omega

private theorem endpoints (h : g.Valid) {e : ℕ × ℕ} (he : e ∈ g.es) :
    e.1 < g.n ∧ e.2 < g.n :=
  ⟨(h.graph.2 e he).1, (h.graph.2 e he).2.1⟩

private theorem job_bounds {e : ℕ × ℕ} (he : e ∈ g.es) :
    g.n ≤ g.job e ∧ g.job e < g.d :=
  ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (List.idxOf_lt_length_iff.mpr he) _⟩

private theorem job_exists {j : ℕ} (h₁ : g.n ≤ j) (h₂ : j < g.d) (h : g.Valid) :
    ∃ e ∈ g.es, j = g.job e := by
  unfold d at h₂
  have hj : j - g.n < g.es.length := by omega
  refine ⟨g.es[j - g.n], List.getElem_mem hj, ?_⟩
  rw [job, h.graph.1.idxOf_getElem _ hj, Nat.add_sub_of_le h₁]

private theorem mem_arcs (h : g.Valid) {i j : ℕ} :
    (i, j) ∈ g.arcs ↔
      (∃ e ∈ g.es, j = g.job e ∧ (i = e.1 ∨ i = e.2)) ∨ g.Padding i j := by
  simp only [arcs, List.mem_append, List.mem_product, List.Ico.mem, List.mem_flatMap,
    List.exists_mem_zipIdx', List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
    or_assoc, Padding]
  apply or_congr_left
  constructor
  · rintro ⟨u, hu, hi⟩
    refine ⟨g.es[u], List.getElem_mem hu, ?_⟩
    rw [job, h.graph.1.idxOf_getElem u hu]
    tauto
  · rintro ⟨e, he, rfl, hi⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp he
    refine ⟨u, hu, ?_⟩
    rw [job, h.graph.1.idxOf_getElem u hu]
    tauto

private theorem shape (h : g.Valid) {i j : ℕ} (hij : (i, j) ∈ g.arcs) :
    (i < g.n ∧ g.n ≤ j ∧ j < g.d) ∨ g.Padding i j := by
  rcases (mem_arcs h).mp hij with ⟨e, he, rfl, hi⟩ | hpad
  · have he' := endpoints h he
    exact .inl ⟨by omega, job_bounds he⟩
  · exact .inr hpad

private theorem precedence (h : g.Valid) : PrecedenceWellFormed (3 * g.m) g.arcs := by
  have hd : g.n ≤ g.d := Nat.le_add_right _ _
  obtain ⟨ha, hb, hc⟩ := bounds h
  refine ⟨?_, { irrefl := ?_, trans := ?_ }⟩
  · rintro ⟨i, j⟩ hij
    have hs := shape h hij
    unfold Padding at hs
    dsimp
    omega
  · intro i hii
    have hs := shape h hii
    unfold Padding at hs
    omega
  · intro i j k hij hjk
    have hs := shape h hij
    have ht := shape h hjk
    apply (mem_arcs h).mpr
    right
    unfold Padding at hs ht ⊢
    omega

private theorem wellFormed (h : g.Valid) : WellFormed (shop g.m g.arcs) := by
  have hm : g.m ≠ 0 := ((Nat.zero_le _).trans_lt h.space).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [shop, StagesWellFormed]
  · simp [shop, List.range_ne_nil.mpr hm]
  · intro l hl
    have hl' := (List.mem_replicate.mp hl).2
    simp [hl', shop]
  · simpa only [shop, List.length_replicate] using precedence h

-- The edge jobs whose two predecessors lie in S.
private def inside (g : Gadget) (S : Finset ℕ) :=
  g.es.filter fun e => decide (e.1 ∈ S ∧ e.2 ∈ S)

private def available (g : Gadget) (S : Finset ℕ) :=
  (g.inside S).toFinset.image g.job

private theorem available_card (h : g.Valid) (S : Finset ℕ) :
    (g.available S).card = (g.inside S).length := by
  have hsub : (g.inside S).Sublist g.es := List.filter_sublist
  rw [available, card_image_of_injOn, List.toFinset_card_of_nodup (h.graph.1.sublist hsub)]
  intro e he f _ hef
  exact (List.idxOf_inj (hsub.subset (List.mem_toFinset.mp he))).mp (Nat.add_left_cancel hef)

private theorem available_iff {S : Finset ℕ} {e : ℕ × ℕ} (he : e ∈ g.es) :
    g.job e ∈ g.available S ↔ e.1 ∈ S ∧ e.2 ∈ S := by
  constructor
  · intro hj
    obtain ⟨f, hf, heq⟩ := mem_image.mp hj
    obtain rfl := (List.idxOf_inj he).mp (Nat.add_left_cancel heq.symm)
    simpa [inside] using (List.mem_filter.mp (List.mem_toFinset.mp hf)).2
  · intro hs
    exact mem_image_of_mem _ (List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨he, decide_eq_true hs⟩))

private theorem dense_iff (h : g.Valid) :
    DensestKSubgraphFeasible (g.n, g.es, g.k, g.r) ↔
      ∃ S : Finset ℕ, S ⊆ range g.n ∧ S.card = g.k ∧ g.r ≤ (g.available S).card := by
  constructor
  · rintro ⟨S, hs, hk, l, hl, hr, he⟩
    refine ⟨S, fun i hi => mem_range.mpr (hs i hi), hk, ?_⟩
    rw [available_card h]
    have hsub : l.Sublist (g.inside S) := by
      have eq : l.filter (fun e => decide (e.1 ∈ S ∧ e.2 ∈ S)) = l :=
        List.filter_eq_self.mpr fun e h' => decide_eq_true (he e h')
      exact eq ▸ hl.filter (fun e => decide (e.1 ∈ S ∧ e.2 ∈ S))
    exact hr.trans hsub.length_le
  · rintro ⟨S, hs, hk, hr⟩
    rw [available_card h] at hr
    refine ⟨S, fun _ hi => mem_range.mp (hs hi), hk, g.inside S, List.filter_sublist, hr, ?_⟩
    intro e he
    exact of_decide_eq_true (List.mem_filter.mp he).2

private theorem available_subset (g : Gadget) (S : Finset ℕ) : g.available S ⊆ Ico g.n g.d := by
  intro i hi
  obtain ⟨e, he, rfl⟩ := mem_image.mp hi
  exact mem_Ico.mpr (job_bounds (List.mem_filter.mp (List.mem_toFinset.mp he)).1)

private theorem first_card (g : Gadget) {S : Finset ℕ} (hs : S ⊆ range g.n) :
    (S ∪ Ico g.d g.a).card = S.card + (g.m - g.k) := by
  have hd : g.n ≤ g.d := Nat.le_add_right _ _
  rw [card_union_of_disjoint, Nat.card_Ico, a, Nat.add_sub_cancel_left]
  exact disjoint_left.mpr fun _ hi hj =>
    (mem_range.mp (hs hi)).not_ge (hd.trans (mem_Ico.mp hj).1)

private theorem second_card (h : g.Valid) {T : Finset ℕ} (ht : T ⊆ Ico g.n g.d) :
    (range g.n ∪ Ico g.d g.b ∪ T).card = 2 * g.m - g.r + T.card := by
  have hd : g.n ≤ g.d := Nat.le_add_right _ _
  have h₁ : Disjoint (range g.n) (Ico g.d g.b) := disjoint_left.mpr fun _ hi hj =>
    (mem_range.mp hi).not_ge (hd.trans (mem_Ico.mp hj).1)
  have h₂ : Disjoint (range g.n ∪ Ico g.d g.b) T := by
    apply disjoint_left.mpr
    intro i hi hj
    have := mem_Ico.mp (ht hj)
    simp only [mem_union, mem_range, mem_Ico] at hi
    omega
  rw [card_union_of_disjoint h₂, card_union_of_disjoint h₁, card_range, Nat.card_Ico]
  have := h.space
  have := h.edges
  unfold d b
  omega

private theorem dense_of_packed (h : g.Valid) (hp : Packed g.m g.arcs) :
    DensestKSubgraphFeasible (g.n, g.es, g.k, g.r) := by
  obtain ⟨X, Y, hxy, hy, cx, cy, order⟩ := hp
  obtain ⟨ha, hb, hc⟩ := bounds h
  -- Each middle padding job has a predecessor and a successor.
  have mid : g.a ∈ Y ∧ g.a ∉ X := by
    have h₁ := order g.a g.b ((mem_arcs h).mpr (.inr (.inr ⟨⟨le_rfl, hb⟩, le_rfl, hc⟩)))
    have h₂ := order g.d g.a ((mem_arcs h).mpr (.inr (.inl ⟨⟨le_rfl, ha⟩, le_rfl, hb.trans hc⟩)))
    exact ⟨h₁.1, h₂.2.1⟩
  have early (i : ℕ) (hi : i ∈ Ico g.d g.a) : i ∈ X :=
    (order i g.a ((mem_arcs h).mpr (.inr (.inl ⟨mem_Ico.mp hi, le_rfl, hb.trans hc⟩)))).2.2 mid.1
  have late (j : ℕ) (hj : j ∈ Y) : j < g.b := by
    by_contra! hj'
    exact mid.2 ((order g.a j ((mem_arcs h).mpr
      (.inr (.inr ⟨⟨le_rfl, hb⟩, hj', mem_range.mp (hy hj)⟩)))).2.2 hj)
  have pred (e : ℕ × ℕ) (he : e ∈ g.es) (i : ℕ) (hi : i = e.1 ∨ i = e.2) :=
    order i (g.job e) ((mem_arcs h).mpr (.inl ⟨e, he, rfl, hi⟩))
  let S := X ∩ range g.n
  have hs : S ⊆ range g.n := inter_subset_right
  have hx : X = S ∪ Ico g.d g.a := by
    apply Subset.antisymm _ (union_subset inter_subset_left (fun _ => early _))
    intro i hi
    by_cases hn : i < g.n
    · exact mem_union_left _ (mem_inter.mpr ⟨hi, mem_range.mpr hn⟩)
    have hd : g.d ≤ i := by
      by_contra! hd'
      obtain ⟨e, he, rfl⟩ := job_exists (le_of_not_gt hn) hd' h
      exact (pred e he _ (.inl rfl)).2.1 hi
    have hi' : i < g.a := by
      by_contra! hi'
      exact (order g.d i ((mem_arcs h).mpr
        (.inr (.inl ⟨⟨le_rfl, ha⟩, hi', mem_range.mp (hy (hxy hi))⟩)))).2.1 hi
    exact mem_union_right _ (mem_Ico.mpr ⟨hd, hi'⟩)
  have cover : Y ⊆ range g.n ∪ Ico g.d g.b ∪ g.available S := by
    intro j hj
    by_cases hn : j < g.n
    · exact mem_union_left _ (mem_union_left _ (mem_range.mpr hn))
    by_cases hd : g.d ≤ j
    · exact mem_union_left _ (mem_union_right _ (mem_Ico.mpr ⟨hd, late j hj⟩))
    obtain ⟨e, he, rfl⟩ := job_exists (le_of_not_gt hn) (lt_of_not_ge hd) h
    obtain ⟨hu, hv⟩ := endpoints h he
    exact mem_union_right _ ((available_iff he).mpr
      ⟨mem_inter.mpr ⟨(pred e he _ (.inl rfl)).2.2 hj, mem_range.mpr hu⟩,
        mem_inter.mpr ⟨(pred e he _ (.inr rfl)).2.2 hj, mem_range.mpr hv⟩⟩)
  have bound := card_le_card cover
  rw [second_card h (available_subset g S)] at bound
  rw [hx, first_card g hs] at cx
  have := h.space
  have := h.vertices
  have := h.edges
  exact (dense_iff h).mpr ⟨S, hs, by omega, by omega⟩

private theorem packed_of_dense (h : g.Valid)
    (hf : DensestKSubgraphFeasible (g.n, g.es, g.k, g.r)) : Packed g.m g.arcs := by
  obtain ⟨S, hs, hk, hr⟩ := (dense_iff h).mp hf
  obtain ⟨T, ht, ct⟩ := exists_subset_card_eq hr
  have ht' := ht.trans (available_subset g S)
  have hd : g.n ≤ g.d := Nat.le_add_right _ _
  obtain ⟨ha, hb, hc⟩ := bounds h
  let X := S ∪ Ico g.d g.a
  let Y := range g.n ∪ Ico g.d g.b ∪ T
  have x_upper (i : ℕ) (hi : i ∈ X) : i < g.a := by
    rcases mem_union.mp hi with h' | h'
    · exact (mem_range.mp (hs h')).trans_le (hd.trans ha.le)
    · exact (mem_Ico.mp h').2
  have y_upper (i : ℕ) (hi : i ∈ Y) : i < g.b := by
    rcases mem_union.mp hi with h' | h'
    · simp only [mem_union, mem_range, mem_Ico] at h'
      omega
    · exact (mem_Ico.mp (ht' h')).2.trans (ha.trans hb)
  have space := h.space
  have hv := h.vertices
  have he := h.edges
  refine ⟨X, Y, ?_, fun i hi => mem_range.mpr ((y_upper i hi).trans hc), ?_, ?_, ?_⟩
  · intro i hi
    apply mem_union_left
    rcases mem_union.mp hi with h' | h'
    · exact mem_union_left _ (hs h')
    · exact mem_union_right _ (mem_Ico.mpr ⟨(mem_Ico.mp h').1, (x_upper i hi).trans hb⟩)
  · rw [first_card g hs, hk]
    omega
  · rw [second_card h ht', ct]
    omega
  intro i j hij
  rcases (mem_arcs h).mp hij with ⟨e, he', rfl, hi⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
  · obtain ⟨hu, hw⟩ := endpoints h he'
    obtain ⟨hlo, hhi⟩ := job_bounds he'
    refine ⟨mem_union_left _ (mem_union_left _ (mem_range.mpr (by omega))), ?_, ?_⟩
    · intro hj
      rcases mem_union.mp hj with h' | h'
      · exact hlo.not_gt (mem_range.mp (hs h'))
      · exact hhi.not_ge (mem_Ico.mp h').1
    · intro hj
      have hmem : g.job e ∈ T := by
        rcases mem_union.mp hj with h' | h'
        · simp only [mem_union, mem_range, mem_Ico] at h'
          omega
        · exact h'
      have insideS := (available_iff he').mp (ht hmem)
      apply mem_union_left
      rcases hi with rfl | rfl
      · exact insideS.1
      · exact insideS.2
  · exact ⟨mem_union_left _ (mem_union_right _ (mem_Ico.mpr ⟨hi.1, hi.2.trans hb⟩)),
      fun hj' => hj.1.not_gt (x_upper j hj'), fun _ => mem_union_right _ (mem_Ico.mpr hi)⟩
  · exact ⟨mem_union_left _ (mem_union_right _ (mem_Ico.mpr ⟨ha.le.trans hi.1, hi.2⟩)),
      fun hj' => (hb.le.trans hj.1).not_gt (x_upper j hj'),
      fun hj' => (hj.1.not_gt (y_upper j hj')).elim⟩

end Gadget

open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open Cslib.Complexity.PolynomialEncoding (PolyRaw)
open Cslib.Complexity.PolynomialEncoding.FrameLoop (polyPack polyIsEmpty polyIte)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)

-- Keep the original graph code as a unary size bound, even though n is now in binary.
private abbrev Input := List Bool × DensestKSubgraphInstance

private def gadget (p : Input) : Gadget :=
  ⟨p.1.length + 1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩

private def reject : Shop := (0, [], [], [], 0)

private def output (p : Input) : Shop :=
  let g := gadget p
  if g.n < g.k ∨ g.es.length < g.r then reject else shop g.m g.arcs

private theorem output_correct (p : Input) (hg : DensestKSubgraph.WellFormed p.2)
    (hs : p.2.1 + p.2.2.1.length < p.1.length + 1) :
    DensestKSubgraph.densestKSubgraphDec (bitEncode p.2) =
      multipurposeOpenShopPrecedenceTotalCompletionTimeDec (bitEncode (output p)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [DensestKSubgraph.densestKSubgraphDec,
    multipurposeOpenShopPrecedenceTotalCompletionTimeDec, bitDecode_bitEncode,
    decide_eq_true_eq, hg, true_and]
  let g := gadget p
  change DensestKSubgraphFeasible (g.n, g.es, g.k, g.r) ↔ _
  by_cases h : g.n < g.k ∨ g.es.length < g.r
  · have ho : output p = reject := by
      simp only [output, show gadget p = g from rfl, ite_eq_left h]
    rw [ho]
    constructor
    · rintro ⟨S, hS, hk, l, hl, hr, _⟩
      have hc : S.card ≤ g.n := by
        rw [← card_range g.n]
        exact card_le_card (fun i hi => mem_range.mpr (hS i hi))
      have he : l.length ≤ g.es.length := hl.length_le
      dsimp only at hk hr
      omega
    · exact fun hw => (hw.1.1.1 rfl).elim
  · have ho : output p = shop g.m g.arcs := by
      simp only [output, show gadget p = g from rfl, ite_eq_right h]
    have hv : g.Valid := ⟨hg, hs, by omega, by omega⟩
    rw [ho, and_iff_right (Gadget.wellFormed hv)]
    exact ⟨fun hf => feasible_of_packed (Gadget.packed_of_dense hv hf),
      fun hf => Gadget.dense_of_packed hv (packed_of_feasible (Gadget.precedence hv) hf)⟩

private theorem polyRange {f : Input → ℕ} (hf : PolyRaw f)
    (hb : ∀ p, f p ≤ 3 * (gadget p).m) : PolyRaw (fun p => List.range (f p)) := by
  apply hf.range (Polynomial.C 3 * (Polynomial.X + 1))
  intro p
  have h := PolyRaw.length_le_encode_list p.1
  apply (hb p).trans
  simp only [gadget, PolyRaw.encode_prod p, List.length_append, length_delimit,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one]
  omega

private theorem polyBlock {l u : Input → ℕ} (hl : PolyRaw l) (hu : PolyRaw u)
    (hb : ∀ p, u p - l p ≤ 3 * (gadget p).m) : PolyRaw (fun p => List.Ico (l p) (u p)) := by
  have h := polyRange (hu.natSub hl) hb
  have hf : PolyRaw (fun q : Input × ℕ => l q.1 + q.2) :=
    (PolyRaw.fst.comp hl).natAdd PolyRaw.snd
  refine (h.listMap (f := fun p i => l p + i) hf).congr fun p => ?_
  simp [List.Ico, List.range'_eq_map_range]

private theorem polyRectangle {l r : Input → List ℕ} (hl : PolyRaw l) (hr : PolyRaw r) :
    PolyRaw (fun p => l p ×ˢ r p) := by
  have hrow : PolyRaw (fun q : Input × ℕ => (r q.1).map (fun j => (q.2, j))) :=
    (PolyRaw.fst.comp hr).listMap (f := fun q j => (q.2, j))
      ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd)
  exact hl.listFlatMap (f := fun p i => (r p).map (fun j => (i, j))) hrow

private theorem polyArcs (hm : PolyRaw (fun p => (gadget p).m))
    (hn : PolyRaw (fun p => (gadget p).n)) (hes : PolyRaw (fun p => (gadget p).es))
    (hk : PolyRaw (fun p => (gadget p).k)) (hr : PolyRaw (fun p => (gadget p).r)) :
    PolyRaw (fun p => (gadget p).arcs) := by
  have hd : PolyRaw (fun p => (gadget p).d) := hn.natAdd (hes.comp PolyRaw.length)
  have ha : PolyRaw (fun p => (gadget p).a) := hd.natAdd (hm.natSub hk)
  have hb : PolyRaw (fun p => (gadget p).b) :=
    (((PolyRaw.const 2).natMul hm).natAdd (hes.comp PolyRaw.length)).natSub hr
  have hc := (PolyRaw.const 3).natMul hm
  have hA := polyBlock hd ha (fun p => by unfold Gadget.a; omega)
  have hBC := polyBlock ha hc (fun p => by omega)
  have hB := polyBlock ha hb (fun p => by unfold Gadget.b Gadget.a Gadget.d; omega)
  have hC := polyBlock hb hc (fun p => by omega)
  have hpad := polyRectangle hA hBC
  have hlast := polyRectangle hB hC
  have hjob : PolyRaw (fun q : Input × ((ℕ × ℕ) × ℕ) => (gadget q.1).n + q.2.2) :=
    (PolyRaw.fst.comp hn).natAdd PolyRaw.snd_snd
  have hu : PolyRaw (fun q : Input × ((ℕ × ℕ) × ℕ) => q.2.1.1) :=
    PolyRaw.snd_fst.comp PolyRaw.fst
  have hv : PolyRaw (fun q : Input × ((ℕ × ℕ) × ℕ) => q.2.1.2) :=
    PolyRaw.snd_fst.comp PolyRaw.snd
  have hinc := hes.listFlatMapIdx (f := fun p q =>
    [(q.1.1, (gadget p).n + q.2), (q.1.2, (gadget p).n + q.2)])
    ((hu.pair hjob).cons (hv.pair hjob).singleton)
  exact (hinc.append hpad).append hlast

private theorem polyOutput : PolyRaw output := by
  have hm : PolyRaw (fun p => (gadget p).m) := (PolyRaw.fst.comp PolyRaw.length).comp PolyRaw.succ
  have hn : PolyRaw (fun p => (gadget p).n) := PolyRaw.snd_fst
  have hes : PolyRaw (fun p => (gadget p).es) := PolyRaw.snd.comp PolyRaw.snd_fst
  have hk : PolyRaw (fun p => (gadget p).k) := PolyRaw.snd_snd.comp PolyRaw.snd_fst
  have hr : PolyRaw (fun p => (gadget p).r) := PolyRaw.snd_snd.comp PolyRaw.snd_snd
  have hμ := (polyRange hm (fun _ => by omega)).singleton
  have hlen := polyRange ((PolyRaw.const 3).natMul hm) (fun _ => le_rfl)
  have hj : PolyRaw (fun p => List.replicate (3 * (gadget p).m) [(1 : ℕ)]) := by
    refine (hlen.listMap (f := fun _ _ => [(1 : ℕ)]) (PolyRaw.const _)).congr fun p => ?_
    rw [List.map_const', List.length_range]
  have ha := polyArcs hm hn hes hk hr
  have hg : PolyRaw (fun p => shop (gadget p).m (gadget p).arcs) :=
    hm.pair (hμ.pair (hj.pair (ha.pair ((PolyRaw.const 6).natMul hm))))
  have guard := PolyRaw.boolOp (· || ·) ((hn.pair hk).comp PolyRaw.natLt)
    (((hes.comp PolyRaw.length).pair hr).comp PolyRaw.natLt)
  exact (guard.ite (PolyRaw.const reject) hg).congr fun p => by simp [output]

private theorem clique_reduction : Cslib.Complexity.PolyManyOneRed cliqueDec
    multipurposeOpenShopPrecedenceTotalCompletionTimeDec := by
  obtain ⟨F, hf, he⟩ := polyOutput
  let f (x : List Bool) := if (cliqueToDensest x).isEmpty then []
    else F (delimit (bitEncode x) ++ cliqueToDensest x)
  refine ⟨f, polyIte (isPolyTime_cliqueToDensest.comp polyIsEmpty) (polyConst [])
    ((polyPack polyEncode isPolyTime_cliqueToDensest).comp hf), fun x => ?_⟩
  rw [cliqueDec_eq_densestKSubgraphDec]
  unfold f
  have bad : DensestKSubgraph.densestKSubgraphDec [] =
      multipurposeOpenShopPrecedenceTotalCompletionTimeDec [] := rfl
  cases hx : decodeKG x with
  | none => simp only [cliqueToDensest, hx]; exact bad
  | some v =>
    obtain ⟨k, n, bits⟩ := v
    by_cases hb : bits.length = (pairs n).length
    · let p : Input := (x, n, edgesOfBits n bits, k, k.choose 2)
      have eq : cliqueToDensest x = bitEncode p.2 := by simp [cliqueToDensest, hx, hb, p]
      have ne : (bitEncode p.2).isEmpty = false := by
        rw [List.isEmpty_eq_false_iff]
        intro hnil
        have hlen := congrArg List.length hnil
        rw [PolyRaw.encode_prod, List.length_append, length_delimit, List.length_nil] at hlen
        omega
      rw [eq, ne, ite_eq_right (by decide : ¬false = true), ← PolyRaw.encode_pair]
      change _ = multipurposeOpenShopPrecedenceTotalCompletionTimeDec (F (bitEncode p))
      rw [he p]
      apply output_correct p (wellFormed_edges n k bits)
      have hsub := (edges_sublist n bits).length_le
      change n + (edgesOfBits n bits).length < x.length + 1
      rw [decodeKG_eq_some_iff.mp hx]
      simp only [encodeKG, List.length_append, List.length_cons, List.length_replicate]
      omega
    · simp only [cliqueToDensest, hx, ite_eq_right hb]
      exact bad

/-- **SAT reduces to `OMPM|prec; p_ij = 1|ΣC_i`.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Brucker (2007), Chapter 10 and Table 5.3; Lenstra and
Rinnooy Kan (1978); Brucker and Knust, *Complexity results for scheduling problems*. -/
public theorem satDec_polyManyOneRed_multipurposeOpenShopPrecedenceTotalCompletionTime :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multipurposeOpenShopPrecedenceTotalCompletionTimeDec :=
  satDec_polyManyOneRed_cliqueDec.trans clique_reduction

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopPrecedenceTotalCompletionTime
