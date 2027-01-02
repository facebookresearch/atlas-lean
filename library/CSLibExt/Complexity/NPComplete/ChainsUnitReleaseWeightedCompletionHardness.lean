/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ChainsUnitReleaseWeightedCompletionDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring

/-!
# SAT reduces to single-machine weighted completion time with chains and release dates

This module proves `satDec_polyManyOneRed_chainsUnitReleaseWeightedCompletion`: SAT reduces in
polynomial time to SINGLE-MACHINE WEIGHTED COMPLETION TIME with chains, unit processing times and
release dates, `1|chain, rⱼ, pⱼ = 1|∑ wⱼCⱼ`. The problem, its encoding and its sources are in
`CSLibExt.Complexity.NPComplete.ChainsUnitReleaseWeightedCompletionDefs`.

The reduction composes Karp's maps from SAT to CLIQUE and from CLIQUE to INDEPENDENT SET with a
reduction from INDEPENDENT SET to the scheduling problem, which is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChainsUnitReleaseWeightedCompletion

open Finset

/-! ### The jobs of a graph -/

-- The graph has the vertices `0, …, n - 1` and the list `es` of edges, and `k` is the target. Every
-- vertex gets a chain of jobs, one for each edge and a last one. The job for the edge at position
-- `p` is the job of round `p`, which consists of the `k` slots from `k * p` on. The jobs of the two
-- endpoints of this edge are released at the last slot of the round. Only the last job of a chain
-- has weight.

private abbrev Edges := List (ℕ × ℕ)

-- Vertex `v` is an endpoint of the edge at position `p`.
private def hit (es : Edges) (p v : ℕ) : Bool :=
  es[p]?.any fun e => decide (v = e.1) || decide (v = e.2)

private theorem hit_iff {es : Edges} {p v : ℕ} :
    hit es p v ↔ ∃ e, es[p]? = some e ∧ (v = e.1 ∨ v = e.2) := by
  simp [hit, Option.any_eq_true]

private theorem lt_of_hit {es : Edges} {p v : ℕ} (h : hit es p v) : p < es.length := by
  obtain ⟨e, he, _⟩ := hit_iff.mp h
  exact (List.getElem?_eq_some_iff.mp he).1

-- The release date of the job of vertex `v` in round `p`.
private def release (k : ℕ) (es : Edges) (p v : ℕ) : ℕ :=
  k * p + if hit es p v then k - 1 else 0

-- The least possible completion time of the chain that completes after `j` others, when there are
-- `m` edges.
private def least (k m j : ℕ) : ℕ := if j < k then k * m + j + 1 else (m + 1) * (j + 1)

-- Twice the sum of these times over all `n` chains.
private def budget (n k m : ℕ) : ℕ :=
  2 * k * (k * m) + k * (k + 1) + (m + 1) * (n * (n + 1) - k * (k + 1))

private theorem sum_least {n k : ℕ} (m : ℕ) (h : k ≤ n) :
    ∑ j : Fin n, 2 * least k m j = budget n k m := by
  rw [Fin.sum_univ_eq_sum_range fun j => 2 * least k m j]
  induction n, h using Nat.le_induction with
  | base =>
    have h (a i : ℕ) : ∑ j ∈ range i, 2 * (a + j + 1) = 2 * i * a + i * (i + 1) := by
      induction i with
      | zero => simp
      | succ i ih => rw [sum_range_succ, ih]; ring
    rw [budget, Nat.sub_self, Nat.mul_zero, Nat.add_zero, ← h]
    exact sum_congr rfl fun j hj => by rw [least, ite_eq_left (mem_range.mp hj)]
  | succ n hn ih =>
    rw [sum_range_succ, ih, least, ite_eq_right (by omega)]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.mul_le_mul hn (Nat.add_le_add_right hn 1))
    have e : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
    rw [budget, budget, e, hd, Nat.add_assoc _ d, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    ring

-- A schedule within the budget: `s p v` is the start time of the job of vertex `v` in round `p`.
private structure Plan (n k : ℕ) (es : Edges) (s : Fin (es.length + 1) → Fin n → ℕ) : Prop where
  inj : ∀ p v q u, s p v = s q u → p = q ∧ v = u
  ready : ∀ (p : Fin (es.length + 1)) (v : Fin n), release k es p v ≤ s p v
  mono : ∀ v, StrictMono fun p => s p v
  cost : ∑ v, 2 * (s (Fin.last _) v + 1) ≤ budget n k es.length

-- At most one endpoint of every edge lies in `S`.
private def Indep {n : ℕ} (es : Edges) (S : Finset (Fin n)) : Prop :=
  ∀ p, ∀ u ∈ S, ∀ w ∈ S, hit es p u → hit es p w → u = w

variable {n k : ℕ} {es : Edges} {s : Fin (es.length + 1) → Fin n → ℕ}

/-! ### An independent set from a schedule -/

private theorem Plan.injOn (h : Plan n k es s) (X : Finset (Fin (es.length + 1) × Fin n)) :
    Set.InjOn (fun x : Fin (es.length + 1) × Fin n => s x.1 x.2) X :=
  fun _ _ _ _ e => Prod.ext_iff.mpr (h.inj _ _ _ _ e)

private theorem Plan.le_last (h : Plan n k es s) (p) (v) : s p v ≤ s (Fin.last _) v :=
  (h.mono v).monotone (Fin.le_last p)

-- Let `e` list the chains in the order of their completion. When the chain at place `j` completes,
-- all jobs of the first `j + 1` chains are done, and the last job of each started no earlier than
-- the last round.
private theorem Plan.least_le (h : Plan n k es s) {e : Equiv.Perm (Fin n)}
    (he : Monotone (s (Fin.last _) ∘ e)) (j : Fin n) :
    least k es.length j ≤ s (Fin.last _) (e j) + 1 := by
  have hle {i} (hi : i ∈ Iic j) : s (Fin.last _) (e i) < s (Fin.last _) (e j) + 1 :=
    Nat.lt_succ_of_le (he (mem_Iic.mp hi))
  have hlast (v : Fin n) : k * es.length ≤ s (Fin.last _) v :=
    (Nat.le_add_right _ _).trans (h.ready (Fin.last _) v)
  unfold least
  split_ifs
  · have := card_le_card_of_injOn (t := Ico (k * es.length) (s (Fin.last _) (e j) + 1))
      (fun i => s (Fin.last _) (e i)) (fun i hi => mem_Ico.mpr ⟨hlast _, hle hi⟩)
      fun i _ i' _ hi => e.injective (h.inj _ _ _ _ hi).2
    rw [Fin.card_Iic, Nat.card_Ico] at this
    have := hlast (e j)
    omega
  · have := card_le_card_of_injOn (s := univ ×ˢ Iic j) (t := range (s (Fin.last _) (e j) + 1))
      (fun x : Fin (es.length + 1) × Fin n => s x.1 (e x.2))
      (fun x hx => mem_range.mpr ((h.le_last _ _).trans_lt (hle (mem_product.mp hx).2)))
      fun x _ y _ hxy => Prod.ext (h.inj _ _ _ _ hxy).1 (e.injective (h.inj _ _ _ _ hxy).2)
    rwa [card_product, card_univ, Fintype.card_fin, Fin.card_Iic, card_range] at this

-- The budget leaves no slack, so `k` chains complete by the end of the last round.
private theorem Plan.exists_early (h : Plan n k es s) (hk : k ≤ n) :
    ∃ S : Finset (Fin n), #S = k ∧ ∀ v ∈ S, ∀ p, s p v < k * (es.length + 1) := by
  let e := Tuple.sort (s (Fin.last _))
  have hle (j : Fin n) (_ : j ∈ univ) :
      2 * least k es.length j ≤ 2 * (s (Fin.last _) (e j) + 1) :=
    Nat.mul_le_mul_left 2 (h.least_le (Tuple.monotone_sort _) j)
  have heq := (sum_eq_sum_iff_of_le hle).mp (le_antisymm (sum_le_sum hle) (by
    rw [Equiv.sum_comp e fun v => 2 * (s (Fin.last _) v + 1), sum_least _ hk]
    exact h.cost))
  refine ⟨(univ.filter fun j : Fin n => (j : ℕ) < k).map e.toEmbedding, ?_, fun v hv p => ?_⟩
  · rw [card_map, Fin.card_filter_val_lt, min_eq_right hk]
  · obtain ⟨j, hj, rfl⟩ := mem_map.mp hv
    have h₁ := h.le_last p (e j)
    have h₂ := heq j (mem_univ j)
    have h₃ := (mem_filter.mp hj).2
    rw [least, ite_eq_left h₃] at h₂
    change s p (e j) < _
    rw [Nat.mul_succ]
    omega

private theorem Plan.exists_indep (h : Plan n k es s) (hk : k ≤ n) :
    ∃ S : Finset (Fin n), #S = k ∧ Indep es S := by
  obtain ⟨S, hS, hlt⟩ := h.exists_early hk
  refine ⟨S, hS, fun p u hu w hw hpu hpw => ?_⟩
  by_contra hne
  have hp := lt_of_hit hpu
  have hk0 : 0 < k := hS ▸ card_pos.mpr ⟨u, hu⟩
  -- The jobs of `S` after round `p` and the two jobs of the edge in round `p` start no earlier than
  -- the last slot of round `p`. They are one more than the slots from there on.
  let q : Fin (es.length + 1) := ⟨p, by omega⟩
  let X := Ioi q ×ˢ S ∪ {(q, u), (q, w)}
  have hX : #X = (es.length - p) * k + 2 := by
    rw [card_union_of_disjoint, card_product, hS, Fin.card_Ioi, card_pair (by simpa using hne)]
    · simp [q]
    · rw [disjoint_left]
      rintro ⟨r, v⟩ hr
      simp [(mem_Ioi.mp (mem_product.mp hr).1).ne']
  have hmem (x) (hx : x ∈ X) : k * p + (k - 1) ≤ s x.1 x.2 ∧ s x.1 x.2 < k * (es.length + 1) := by
    have hr := h.ready x.1 x.2
    unfold release at hr
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨h₁, h₂⟩ := mem_product.mp hx
      have h₃ := Nat.mul_le_mul_left k (Nat.succ_le_of_lt (Fin.lt_def.mp (mem_Ioi.mp h₁)))
      rw [Nat.mul_succ] at h₃
      exact ⟨by simp only [q] at h₃; omega, hlt _ h₂ _⟩
    · rcases mem_insert.mp hx with rfl | hx
      · rw [ite_eq_left hpu] at hr
        exact ⟨hr, hlt _ hu _⟩
      · obtain rfl := mem_singleton.mp hx
        rw [ite_eq_left hpw] at hr
        exact ⟨hr, hlt _ hw _⟩
  have := card_le_card_of_injOn (t := Ico (k * p + (k - 1)) (k * (es.length + 1)))
    (fun x => s x.1 x.2) (fun x hx => mem_Ico.mpr (hmem x hx)) (h.injOn X)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hp
  rw [hX, Nat.card_Ico, hd, show p + d + 1 - p = d + 1 by omega,
    show k * (p + d + 1 + 1) = k * p + (d + 1) * k + k by ring] at this
  omega

/-! ### A schedule from an independent set -/

-- In every round the vertices of `S` can take the `k` slots so that an endpoint of the edge of the
-- round gets the last one.
private theorem Indep.exists_slots {S : Finset (Fin n)} (hS : Indep es S) (ρ : Equiv.Perm (Fin n))
    (hρ : ∀ v ∈ S, (ρ v : ℕ) < k) (p : ℕ) :
    ∃ f : Fin n → ℕ, Set.InjOn f S ∧ (∀ v ∈ S, f v < k) ∧ (∀ v ∈ S, hit es p v → f v = k - 1) ∧
      (es.length ≤ p → ∀ v, f v = ρ v) := by
  have hinj : Function.Injective fun v => (ρ v : ℕ) := Fin.val_injective.comp ρ.injective
  by_cases h : ∃ u ∈ S, hit es p u
  · obtain ⟨u, hu, hpu⟩ := h
    have := hρ u hu
    refine ⟨fun v => Equiv.swap (ρ u : ℕ) (k - 1) (ρ v),
      ((Equiv.injective _).comp hinj).injOn, fun v hv => ?_, fun v hv hpv => ?_, fun hp => ?_⟩
    · have := hρ v hv
      dsimp only
      rw [Equiv.swap_apply_def]
      split_ifs <;> omega
    · obtain rfl := hS p v hv u hu hpv hpu
      exact Equiv.swap_apply_left _ _
    · exact absurd (lt_of_hit hpu) (by omega)
  · exact ⟨fun v => ρ v, hinj.injOn, hρ, fun v hv hpv => absurd ⟨v, hv, hpv⟩ h, fun _ _ => rfl⟩

private theorem Indep.exists_plan {S : Finset (Fin n)} (hS : Indep es S) (hc : #S = k)
    (hk : k ≤ n) : ∃ s, Plan n k es s := by
  -- Number the vertices so that those of `S` come first.
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Equiv.Perm (Fin n), ∀ v, (ρ v : ℕ) < k ↔ v ∈ S := by
    let e : {v // v ∈ S} ≃ {v : Fin n // (v : ℕ) < k} := Fintype.equivOfCardEq (by
      rw [Fintype.card_coe, Fintype.card_subtype, Fin.card_filter_val_lt, min_eq_right hk, hc])
    refine ⟨e.extendSubtype, fun v => ⟨fun h => ?_, e.extendSubtype_mem v⟩⟩
    by_contra hv
    exact e.extendSubtype_not_mem v hv h
  choose f hinj hlt hlast hρ' using hS.exists_slots ρ fun v hv => (hρ v).mpr hv
  -- The chains of `S` run in the rounds, the other chains one after another behind them.
  have hsep (p : Fin (es.length + 1)) (v) (hv : v ∈ S) : k * p + f p v < k * (es.length + 1) :=
    calc _ < k * p + k := Nat.add_lt_add_left (hlt p v hv) _
      _ = k * (p + 1) := (Nat.mul_succ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_left k p.isLt
  have hlate (v) (hv : v ∉ S) : k * (es.length + 1) ≤ (es.length + 1) * ρ v := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_of_not_lt fun h => hv ((hρ v).mp h))
  refine ⟨fun p v => if v ∈ S then k * p + f p v else (es.length + 1) * ρ v + p,
    fun p v q u h => ?_, fun p v => ?_, fun v => ?_, ?_⟩
  · have := p.isLt
    have := q.isLt
    split_ifs at h with hv hu hu
    · have h₁ := hlt p v hv
      have h₂ := hlt q u hu
      have hp := congrArg (· / k) h
      have hf := congrArg (· % k) h
      simp only [Nat.mul_add_div (by omega : 0 < k), Nat.div_eq_of_lt h₁, Nat.div_eq_of_lt h₂,
        Nat.mul_add_mod, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂, Nat.add_zero] at hp hf
      obtain rfl : p = q := Fin.ext hp
      exact ⟨rfl, hinj p hv hu hf⟩
    · have := hsep p v hv
      have := hlate u hu
      omega
    · have := hsep q u hu
      have := hlate v hv
      omega
    · have hv := congrArg (· / (es.length + 1)) h
      have hp := congrArg (· % (es.length + 1)) h
      simp only [Nat.mul_add_div (Nat.succ_pos es.length), Nat.div_eq_of_lt p.isLt,
        Nat.div_eq_of_lt q.isLt, Nat.mul_add_mod, Nat.mod_eq_of_lt p.isLt,
        Nat.mod_eq_of_lt q.isLt, Nat.add_zero] at hv hp
      exact ⟨Fin.ext hp, ρ.injective (Fin.ext hv)⟩
  · unfold release
    split_ifs with hp hv hv
    · rw [hlast p v hv hp]
    · have := hlate v hv
      have := Nat.mul_le_mul_left k p.isLt
      rw [Nat.mul_succ] at this
      omega
    · omega
    · have := hlate v hv
      have := Nat.mul_le_mul_left k p.isLt.le
      omega
  · refine Fin.strictMono_iff_lt_succ.mpr fun p => ?_
    simp only [Fin.val_castSucc, Fin.val_succ]
    split_ifs with hv
    · have := hlt p v hv
      rw [Nat.mul_succ]
      omega
    · omega
  · rw [← sum_least _ hk, ← Equiv.sum_comp ρ fun j : Fin n => 2 * least k es.length j]
    refine sum_le_sum fun v _ => Nat.mul_le_mul_left 2 ?_
    simp only [least, hρ, Fin.val_last]
    split_ifs with hv
    · rw [hρ' _ le_rfl]
    · rw [Nat.mul_succ]
      omega

/-! ### The scheduling instance -/

variable (n k es) in
-- The job of vertex `v` in round `p` has the index `v + n * p`. The last round has no edge.
private def chains : ChainsUnitReleaseWeightedCompletionInstance :=
  ((List.range ((es.length + 1) * n)).map fun t =>
      (release k es (t / n) (t % n), if t / n = es.length then 2 else 0),
    (List.range (es.length * n)).map fun t => (t, t + n), budget n k es.length)

variable (n k es) in
private def job : Fin (es.length + 1) × Fin n ≃ Job (chains n k es) :=
  finProdFinEquiv.trans (finCongr (by simp [chains]))

private theorem job_val (x : Fin (es.length + 1) × Fin n) :
    (job n k es x : ℕ) = x.2 + n * x.1 := rfl

private theorem job_div_mod (x : Fin (es.length + 1) × Fin n) :
    (job n k es x : ℕ) / n = x.1 ∧ (job n k es x : ℕ) % n = x.2 := by
  have hv := x.2.isLt
  rw [job_val, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hv, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
  exact ⟨rfl, rfl⟩

private theorem releaseDate_job (x : Fin (es.length + 1) × Fin n) :
    releaseDate (chains n k es) (job n k es x) = release k es x.1 x.2 := by
  rw [← (job_div_mod (k := k) x).1, ← (job_div_mod (k := k) x).2]
  simp [releaseDate, chains]

private theorem weight_job (x : Fin (es.length + 1) × Fin n) :
    weight (chains n k es) (job n k es x) = if (x.1 : ℕ) = es.length then 2 else 0 := by
  rw [← (job_div_mod (k := k) x).1]
  simp [weight, chains]

private theorem arc_iff {j j' : Job (chains n k es)} :
    Arc (chains n k es) j j' ↔ (j : ℕ) < es.length * n ∧ (j' : ℕ) = j + n := by
  simp only [Arc, chains, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨t, ht, h₁, h₂⟩
    omega
  · exact fun h => ⟨j, h.1, rfl, h.2.symm⟩

private theorem chains_wellFormed : WellFormed (chains n k es) := by
  have hlen : (chains n k es).1.length = es.length * n + n := by
    simp [chains, Nat.succ_mul]
  refine ⟨fun a ha => ?_, ?_, ?_, fun j hj => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    have := List.mem_range.mp ht
    omega
  · simpa [chains, Function.comp_def] using List.nodup_range
  · simpa [chains, Function.comp_def] using List.nodup_range.map (add_left_injective n)
  · have step {j j' : Job (chains n k es)} (h : Arc (chains n k es) j j') : (j : ℕ) < j' := by
      obtain ⟨h₁, h₂⟩ := arc_iff.mp h
      have := Nat.pos_of_ne_zero fun hn : n = 0 => by simp [hn] at h₁
      omega
    have key {j j' : Job (chains n k es)} (h : Precedes (chains n k es) j j') : (j : ℕ) < j' := by
      induction h with
      | single h => exact step h
      | tail _ h ih => exact ih.trans (step h)
    exact (key hj).ne rfl

private theorem chains_feasible_iff :
    ChainsUnitReleaseWeightedCompletionFeasible (chains n k es) ↔ ∃ s, Plan n k es s := by
  have hsum (σ : Job (chains n k es) → ℕ) : ∑ j, weight (chains n k es) j * (σ j + 1) =
      ∑ v, 2 * (σ (job n k es (Fin.last _, v)) + 1) := by
    rw [← (job n k es).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_castSucc]
    simp [weight_job, (Fin.isLt _).ne]
  -- The arcs lead from each job of a vertex to its job in the next round.
  have harc (p : Fin es.length) (v : Fin n) :
      Arc (chains n k es) (job n k es (p.castSucc, v)) (job n k es (p.succ, v)) := by
    rw [arc_iff, job_val, job_val]
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.mul_succ, Nat.add_assoc, and_true]
    have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt p.isLt)
    rw [Nat.mul_succ, Nat.mul_comm n es.length] at this
    omega
  constructor
  · rintro ⟨σ, hσ, hr, hp, hc⟩
    refine ⟨fun p v => σ (job n k es (p, v)), fun p v q u e => ?_, fun p v => ?_, fun v => ?_, ?_⟩
    · exact Prod.mk.inj ((job n k es).injective (hσ.1 e))
    · exact (releaseDate_job (p, v)).symm.trans_le (hr _)
    · exact Fin.strictMono_iff_lt_succ.mpr fun p => hp _ _ (.single (harc p v))
    · rw [hsum] at hc
      exact hc
  · rintro ⟨s, h⟩
    refine ⟨fun j => s ((job n k es).symm j).1 ((job n k es).symm j).2, ⟨?_, fun _ _ h => h⟩,
      fun j => ?_, fun j j' hj => ?_, ?_⟩
    · intro j j' e
      exact (job n k es).symm.injective (Prod.ext_iff.mpr (h.inj _ _ _ _ e))
    · obtain ⟨x, rfl⟩ := (job n k es).surjective j
      simpa only [releaseDate_job, Equiv.symm_apply_apply] using h.ready x.1 x.2
    · have step {j j' : Job (chains n k es)} (hj : Arc (chains n k es) j j') :
          s ((job n k es).symm j).1 ((job n k es).symm j).2 + 1 ≤
            s ((job n k es).symm j').1 ((job n k es).symm j').2 := by
        obtain ⟨⟨p, v⟩, rfl⟩ := (job n k es).surjective j
        have ⟨h₁, h₂⟩ := arc_iff.mp hj
        rw [job_val] at h₁ h₂
        have hp : (p : ℕ) < es.length := by
          by_contra hp
          have := Nat.mul_le_mul_left n (Nat.le_of_not_lt hp)
          rw [Nat.mul_comm n es.length] at this
          dsimp only at h₁
          omega
        obtain ⟨p, rfl⟩ : ∃ q : Fin es.length, p = q.castSucc := ⟨⟨p, hp⟩, rfl⟩
        obtain rfl : j' = job n k es (p.succ, v) := Fin.ext (by
          rw [h₂, job_val]
          simp [Nat.mul_succ, Nat.add_assoc])
        simpa only [Equiv.symm_apply_apply] using Nat.succ_le_of_lt (h.mono v p.castSucc_lt_succ)
      induction hj with
      | single hj => exact step hj
      | tail _ hj ih => exact (ih.trans (Nat.le_succ _)).trans (step hj)
    · rw [hsum]
      simp only [Equiv.symm_apply_apply]
      exact h.cost

/-! ### The reduction from INDEPENDENT SET -/

open BitstringEncoding ComplexityTheory
open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open FrameLoop (polyHead polyIsEmpty polyIte polyPack)
open KeyTheorems.PHCollapse (polyConst polyEncode)
open PolyRaw (const fst snd pair snd_fst snd_snd natAdd natSub natMul natDiv natLt natEq listMap)

private theorem indep_iff {bits : List Bool} (hb : bits.length = (pairs n).length)
    (S : Finset (Fin n)) :
    Indep (edgesOfBits n bits) S ↔ (toGraph n bits).IsIndepSet S := by
  constructor
  · intro hS u hu w hw hne hadj
    have key {u w : Fin n} (hu : u ∈ S) (hw : w ∈ S) (hlt : u < w)
        (h : (toGraph n bits).Adj u w) : False := by
      obtain ⟨p, hp⟩ := List.getElem?_of_mem ((mem_edges hb hlt w.isLt).mpr h.2)
      exact hlt.ne (hS p u hu w hw (hit_iff.mpr ⟨_, hp, .inl rfl⟩) (hit_iff.mpr ⟨_, hp, .inr rfl⟩))
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key hu hw hlt hadj
    · exact key hw hu hlt hadj.symm
  · intro hS p u hu w hw hpu hpw
    obtain ⟨e, he, hue⟩ := hit_iff.mp hpu
    obtain ⟨e', he', hwe⟩ := hit_iff.mp hpw
    obtain rfl : e = e' := Option.some.inj (he.symm.trans he')
    have hmem := List.mem_of_getElem? he
    have hlt := edge_increasing hmem
    have hadj := (mem_edges hb hlt.1 hlt.2).mp hmem
    by_contra hne
    refine hS hu hw hne ⟨hne, ?_⟩
    rcases hue with h₁ | h₁ <;> rcases hwe with h₂ | h₂
    · exact absurd (Fin.ext (h₁.trans h₂.symm)) hne
    · rwa [h₁, h₂]
    · rwa [adjBits_comm, h₁, h₂]
    · exact absurd (Fin.ext (h₁.trans h₂.symm)) hne

-- `cliqueToDensest` reads the vertex count, the edges and the target of an encoded graph instance.
-- It sends every other string, a no-instance, to the empty string.
private theorem read_graph (x : List Bool) :
    cliqueToDensest x = [] ∧ indSetDec x = false ∨
      ∃ (n : ℕ) (es : Edges) (k c : ℕ), n ≤ x.length ∧ cliqueToDensest x = bitEncode (n, es, k, c) ∧
        (indSetDec x = true ↔ ∃ S : Finset (Fin n), #S = k ∧ Indep es S) := by
  cases hx : decodeKG x with
  | none => exact .inl ⟨by simp [cliqueToDensest, hx], kgDec_of_decodeKG_eq_none hx⟩
  | some d =>
    obtain ⟨k, n, bits⟩ := d
    obtain rfl := decodeKG_eq_some_iff.mp hx
    by_cases hb : bits.length = (pairs n).length
    · refine .inr ⟨n, edgesOfBits n bits, k, k.choose 2, ?_, by simp [cliqueToDensest, hb], ?_⟩
      · simp only [encodeKG, List.length_append, List.length_replicate, List.length_cons]
        omega
      · rw [indSetDec, kgDec_encodeKG_eq_true, and_iff_right hb]
        exact exists_congr fun S => by rw [indep_iff hb, SimpleGraph.isNIndepSet_iff, and_comm]
    · refine .inl ⟨by simp [cliqueToDensest, hb], ?_⟩
      rw [Bool.eq_false_iff, indSetDec, Ne, kgDec_encodeKG_eq_true]
      exact fun h => hb h.1

-- An encoded graph instance `x`, with its vertex count, edges and target.
private abbrev Input := List Bool × ℕ × Edges × ℕ × ℕ

-- The vertex count, cut off at the length of `x`.
private def count (a : Input) : ℕ := a.1.length - (a.1.length - a.2.1)

-- A target above the vertex count gives a malformed instance.
private def build (a : Input) : ChainsUnitReleaseWeightedCompletionInstance :=
  if decide (count a < a.2.2.2.1) then ([], [(0, 0)], 0) else chains (count a) a.2.2.2.1 a.2.2.1

private theorem dec_build {a : Input} (ha : a.2.1 ≤ a.1.length) :
    chainsUnitReleaseWeightedCompletionDec (bitEncode (build a)) = true ↔
      ∃ S : Finset (Fin a.2.1), #S = a.2.2.2.1 ∧ Indep a.2.2.1 S := by
  have hc : count a = a.2.1 := by unfold count; omega
  rw [chainsUnitReleaseWeightedCompletionDec, bitDecode_bitEncode, build, hc]
  simp only [decide_eq_true_eq]
  split_ifs with hk
  · refine iff_of_false (fun h => by simpa using h.1.1 (0, 0)) fun ⟨S, hS, _⟩ => ?_
    have := S.card_le_univ
    rw [Fintype.card_fin] at this
    omega
  · rw [and_iff_right chains_wellFormed, chains_feasible_iff]
    have hk := Nat.le_of_not_lt hk
    exact ⟨fun ⟨_, h⟩ => h.exists_indep hk, fun ⟨_, hS, h⟩ => h.exists_plan hS hk⟩

private theorem polyCount : PolyRaw count :=
  natSub (fst.comp .length) (natSub (fst.comp .length) snd_fst)

private theorem polyEdges : PolyRaw (fun a : Input => a.2.2.1) := snd_snd.comp fst

private theorem polyTarget : PolyRaw (fun a : Input => a.2.2.2.1) := snd_snd.comp snd_fst

private theorem polyRound : PolyRaw (fun x : Input × ℕ => x.2 / count x.1) :=
  natDiv snd (fst.comp polyCount)

private theorem polyVertex : PolyRaw (fun x : Input × ℕ => x.2 % count x.1) :=
  (pair snd (fst.comp polyCount)).comp BinaryNatArith.natMod_raw

private theorem polyHit :
    PolyRaw (fun x : Input × ℕ => hit x.1.2.2.1 (x.2 / count x.1) (x.2 % count x.1)) := by
  have row : PolyRaw (fun x : Input × ℕ => x.1.2.2.1.map fun e =>
      decide (x.2 % count x.1 = e.1) || decide (x.2 % count x.1 = e.2)) :=
    listMap (f := fun (x : Input × ℕ) e =>
      decide (x.2 % count x.1 = e.1) || decide (x.2 % count x.1 = e.2)) (fst.comp polyEdges)
      (.boolOp or ((pair (fst.comp polyVertex) snd_fst).comp natEq)
        ((pair (fst.comp polyVertex) snd_snd).comp natEq))
  refine (((pair row polyRound).comp .dropTakeOne).comp (.of_bits (polyHead polyId))).congr
    fun x => ?_
  dsimp only
  rw [List.headD_eq_head?_getD, List.head?_take, ite_eq_right one_ne_zero, List.head?_drop,
    List.getElem?_map]
  cases h : x.1.2.2.1[x.2 / count x.1]? <;> simp [hit, h]

private theorem polyBudget :
    PolyRaw (fun a : Input => budget (count a) a.2.2.2.1 a.2.2.1.length) := by
  have m := polyEdges.comp .length
  have sq {f : Input → ℕ} (h : PolyRaw f) := natMul h (natAdd h (const 1))
  exact natAdd (natAdd (natMul (natMul (const 2) polyTarget) (natMul polyTarget m)) (sq polyTarget))
    (natMul (natAdd m (const 1)) (natSub (sq polyCount) (sq polyTarget)))

private theorem polyBuild : PolyRaw build := by
  have m := polyEdges.comp .length
  have size (a : Input) : (a.2.2.1.length + 1) * count a ≤
      ((Polynomial.X + 1) * Polynomial.X : Polynomial ℕ).eval (bitEncode a).length := by
    have := PolyRaw.length_le_encode_list a.1
    have := PolyRaw.length_le_encode_list a.2.2.1
    have hc : count a ≤ a.1.length := Nat.sub_le _ _
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    apply Nat.mul_le_mul <;>
      simp only [PolyRaw.encode_prod, List.length_append, length_delimit] <;> omega
  have jobs := listMap (f := fun (a : Input) t =>
      (release a.2.2.2.1 a.2.2.1 (t / count a) (t % count a),
        if decide (t / count a = a.2.2.1.length) then 2 else 0))
    (PolyRaw.range (natMul (natAdd m (const 1)) polyCount) _ size)
    (pair (natAdd (natMul (fst.comp polyTarget) polyRound)
        (.ite polyHit (natSub (fst.comp polyTarget) (const 1)) (const 0)))
      (.ite ((pair polyRound (fst.comp m)).comp natEq) (const 2) (const 0)))
  have arcs := listMap (f := fun (a : Input) t => (t, t + count a))
    (PolyRaw.range (natMul m polyCount) _ fun a =>
      (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (size a))
    (pair snd (natAdd snd (fst.comp polyCount)))
  refine (PolyRaw.ite ((pair polyCount polyTarget).comp natLt) (const ([], [(0, 0)], 0))
    (pair jobs (pair arcs polyBudget))).congr fun a => ?_
  simp [build, chains]

private theorem indSetDec_polyManyOneRed :
    PolyManyOneRed indSetDec chainsUnitReleaseWeightedCompletionDec := by
  obtain ⟨F, hF, hFe⟩ := polyBuild
  have hG := isPolyTime_cliqueToDensest
  refine ⟨fun x => if (cliqueToDensest x).isEmpty then [] else
    F (delimit (bitEncode x) ++ cliqueToDensest x),
    polyIte (hG.comp polyIsEmpty) (polyConst []) ((polyPack polyEncode hG).comp hF), fun x => ?_⟩
  dsimp only
  rcases read_graph x with ⟨h₁, h₂⟩ | ⟨n, es, k, c, hn, h₁, h₂⟩
  · rw [h₁, h₂]
    rfl
  · have hne : (bitEncode (n, es, k, c)).isEmpty = false := by
      rw [PolyRaw.encode_pair]
      cases bitEncode n <;> rfl
    rw [Bool.eq_iff_iff, h₂, h₁, hne]
    change _ ↔ chainsUnitReleaseWeightedCompletionDec (F (bitEncode ((x, n, es, k, c) : Input))) = _
    rw [hFe]
    exact (dec_build (a := (x, n, es, k, c)) hn).symm

/-- **SAT reduces to SINGLE-MACHINE WEIGHTED COMPLETION TIME with chains, unit processing times
and release dates.** The reduction is polynomial-time and preserves the decision on every bit
string.

For the underlying NP-hardness result: Lenstra and Rinnooy Kan (1980), Theorem 3 (NP-hardness). -/
public theorem satDec_polyManyOneRed_chainsUnitReleaseWeightedCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec chainsUnitReleaseWeightedCompletionDec :=
  (satDec_polyManyOneRed_cliqueDec.trans cliqueDec_polyManyOneRed_indSetDec).trans
    indSetDec_polyManyOneRed

end MetaMathlibExt.Complexity.NPComplete.ChainsUnitReleaseWeightedCompletion
