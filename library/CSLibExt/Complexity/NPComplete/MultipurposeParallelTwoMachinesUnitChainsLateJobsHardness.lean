/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsLateJobsDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Data.List.ToChunksUniform

/-!
# SAT reduces to unit chains on two multipurpose machines with late jobs

This module proves
`satDec_polyManyOneRed_multipurposeParallelTwoMachinesUnitChainsLateJobs`: SAT reduces to
`PMPM2|chains; pᵢ = 1|ΣUᵢ` in polynomial time.

The map is the repository's reduction of SAT to 3-COLOR (`Cslib.Complexity.Karp.reduceCol`),
followed by a reduction of 3-COLOR derived here, in which every job may run on the first machine
only. A graph on `V` vertices gives `3 * V` chains, one for each vertex and color, and a list of
`T` conflicts: two colors of one vertex, or one color at both ends of an edge. A chain has three
jobs for each conflict. For the `b`-th conflict (`b < T`), one of the three has the due date
`V * (3 * b + 2) + 1`: the third one if the chain takes part in the conflict, and the second one
otherwise. All other jobs have the due date `0`, so they are late. All but `V * T` jobs may be late.
The map takes for `V` the length of the graph's unary code, which adds isolated vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsLateJobs

open Finset

/-! ### Chains of unit jobs on one machine

There are `m` chains of `L` jobs. The `p`-th job of chain `i` has the number `i * L + p`, and the
start times are a function `s` of the job number. Chain `i` has `T` due dates: the `b`-th one,
`due q b`, is that of its job `3 * b + 1 + f i b`, where `f i b` is `0` or `1`. -/

private def due (q b : ℕ) : ℕ := q * (3 * b + 2) + 1

section Selection

variable {m q T L : ℕ} {f : ℕ → ℕ → ℕ}

private theorem index_div {i p : ℕ} (hp : p < L) : (i * L + p) / L = i := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hp, Nat.zero_add]

private theorem index_lt {i p : ℕ} (hi : i < m) (hp : p < L) : i * L + p < m * L := by
  rwa [← Nat.div_lt_iff_lt_mul (by omega), index_div hp]

-- If a schedule meets at least `q * T` due dates, then there are `q` chains of which at most one
-- has `f i b = 1`, for each `b < T`.
private theorem exists_selection (hT : 0 < T) (hL : 3 * T ≤ L) (hf : ∀ i b, f i b ≤ 1) {s : ℕ → ℕ}
    (hinj : Set.InjOn s (Set.Iio (m * L)))
    (hs : ∀ j, j + 1 < m * L → j / L = (j + 1) / L → s j < s (j + 1))
    (hcard : q * T ≤ ∑ b ∈ range T, #{i ∈ range m | s (i * L + (3 * b + 1 + f i b)) < due q b}) :
    ∃ A ⊆ range m, #A = q ∧ ∀ b < T, ∑ i ∈ A, f i b ≤ 1 := by
  -- The chains that meet their `b`-th due date, and the number of jobs of chain `i` that start
  -- before that date.
  let A (b : ℕ) : Finset ℕ := {i ∈ range m | s (i * L + (3 * b + 1 + f i b)) < due q b}
  let started (i b : ℕ) : ℕ := #{p ∈ range L | s (i * L + p) < due q b}
  have hAm (b : ℕ) : A b ⊆ range m := filter_subset _ _
  have mono {i p p' : ℕ} (hi : i < m) (hpp' : p ≤ p') (hp' : p' < L) :
      s (i * L + p) ≤ s (i * L + p') := by
    induction p', hpp' using Nat.le_induction with
    | base => exact le_rfl
    | succ p' _ ih =>
      exact (ih (by omega)).trans (hs _ (index_lt (p := p' + 1) hi hp')
        ((index_div (by omega)).trans (index_div (p := p' + 1) hp').symm)).le
  have cap (B : Finset ℕ) (hB : B ⊆ range m) (b : ℕ) : ∑ i ∈ B, started i b ≤ due q b := by
    rw [← card_sigma]
    refine (card_le_card_of_injOn (t := range (due q b)) (fun j => s (j.1 * L + j.2))
      (fun j hj => ?_) fun j hj j' hj' e => ?_).trans_eq (card_range _)
    · exact mem_range.mpr (mem_filter.mp (mem_sigma.mp hj).2).2
    · obtain ⟨hi, hp⟩ := mem_sigma.mp hj
      obtain ⟨hi', hp'⟩ := mem_sigma.mp hj'
      have hp := mem_range.mp (mem_filter.mp hp).1
      have hp' := mem_range.mp (mem_filter.mp hp').1
      have h := hinj (index_lt (mem_range.mp (hB hi)) hp) (index_lt (mem_range.mp (hB hi')) hp') e
      exact Sigma.ext (by rw [← index_div (i := j.1) hp, h, index_div hp'])
        (heq_of_eq (by rw [← Nat.mul_add_mod_of_lt (a := j.1) hp, h, Nat.mul_add_mod_of_lt hp']))
  have big {i b : ℕ} (hb : b < T) (hi : i ∈ A b) : 3 * b + 2 + f i b ≤ started i b := by
    obtain ⟨him, hi⟩ := mem_filter.mp hi
    have := hf i b
    rw [← card_range (3 * b + 2 + f i b)]
    refine card_le_card fun p hp => ?_
    have hp := mem_range.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),
      (mono (mem_range.mp him) (by omega) (by omega)).trans_lt hi⟩
  have grow (i b : ℕ) : started i b ≤ started i (b + 1) := by
    refine card_le_card (monotone_filter_right _ fun p _ hp => lt_of_lt_of_le hp ?_)
    unfold due
    gcongr
    omega
  have low {b : ℕ} (hb : b < T) : #(A b) * (3 * b + 2) ≤ ∑ i ∈ A b, started i b := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun i hi => (Nat.le_add_right _ _).trans (big hb hi)
  have small {b : ℕ} (hb : b < T) : #(A b) ≤ q := by
    have h := (low hb).trans (cap _ (hAm b) b)
    by_contra hq
    have := Nat.mul_le_mul_right (3 * b + 2) (not_le.mp hq)
    rw [Nat.succ_mul] at this
    unfold due at h
    omega
  have full {b : ℕ} (hb : b < T) : #(A b) = q := by
    have hle : ∀ b ∈ range T, #(A b) ≤ q := fun b hb => small (mem_range.mp hb)
    refine (sum_eq_sum_iff_of_le hle).mp (le_antisymm (sum_le_sum hle) ?_) b (mem_range.mpr hb)
    rwa [sum_const, card_range, smul_eq_mul, mul_comm]
  -- A chain that met the `b`-th due date but not the next one would take time from the `q` chains
  -- that meet the next one.
  have step {b : ℕ} (hb : b + 1 < T) : A b = A (b + 1) := by
    refine eq_of_subset_of_card_le (fun i hi => ?_) (by rw [full hb, full (by omega)])
    by_contra hn
    have h₁ := cap _ (insert_subset (hAm b hi) (hAm (b + 1))) (b + 1)
    rw [sum_insert hn] at h₁
    have h₂ := low hb
    have h₃ := (big (by omega) hi).trans (grow i b)
    rw [full hb] at h₂
    unfold due at h₁
    omega
  have same {b : ℕ} (hb : b < T) : A b = A 0 := by
    induction b with
    | zero => rfl
    | succ b ih => rw [← step hb, ih (by omega)]
  refine ⟨A 0, hAm 0, full hT, fun b hb => ?_⟩
  have h₁ := cap _ (hAm 0) b
  have h₂ : ∑ i ∈ A 0, (3 * b + 2 + f i b) ≤ ∑ i ∈ A 0, started i b :=
    sum_le_sum fun i hi => big hb (same hb ▸ hi)
  rw [sum_add_distrib, sum_const, full hT, smul_eq_mul] at h₂
  unfold due at h₁
  omega

-- Conversely, some schedule meets all due dates of `q` such chains.
private theorem exists_schedule (hL : 3 * T ≤ L) (hf : ∀ i b, f i b ≤ 1) {A : Finset ℕ}
    (hAm : A ⊆ range m) (hAq : #A = q) (hA : ∀ b < T, ∑ i ∈ A, f i b ≤ 1) :
    ∃ s : ℕ → ℕ, Set.InjOn s (Set.Iio (m * L)) ∧
      (∀ j, j + 1 < m * L → j / L = (j + 1) / L → s j < s (j + 1)) ∧
      ∀ i ∈ A, ∀ b < T, s (i * L + (3 * b + 1 + f i b)) < due q b := by
  -- Order the jobs of these chains by the number of due dates before them in their chain, and put
  -- the other chains last.
  let level (i p : ℕ) : ℕ := if i ∈ A then (p + 1 - f i (p / 3)) / 3 else T
  let key (j : ℕ) : ℕ ×ₗ ℕ := toLex (level (j / L) (j % L), j)
  let s (j : ℕ) : ℕ := #{j' ∈ range (m * L) | key j' < key j}
  have rank {j j' : ℕ} (hj : j < m * L) (h : key j < key j') : s j < s j' :=
    card_lt_card (ssubset_iff_of_subset (monotone_filter_right _ fun _ _ h' => h'.trans h)
      |>.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr hj, h⟩, by simp⟩)
  refine ⟨s, fun j hj j' hj' e => ?_, fun j hj hdiv => ?_, fun i hiA b hb => ?_⟩
  · rcases lt_trichotomy (key j) (key j') with h | h | h
    · exact absurd e (rank hj h).ne
    · exact congrArg (fun k => (ofLex k).2) h
    · exact absurd e (rank hj' h).ne'
  · refine rank (by omega) (Prod.Lex.toLex_lt_toLex.mpr
      ((lt_or_eq_of_le ?_).imp_right fun h => ⟨h, j.lt_succ_self⟩))
    have h₁ := Nat.div_add_mod j L
    have h₂ := Nat.div_add_mod (j + 1) L
    have h₃ := hf (j / L) ((j + 1) % L / 3)
    dsimp only [level]
    rw [← hdiv] at h₂ ⊢
    split_ifs <;> omega
  · have hfb := hf i b
    have hp : 3 * b + 1 + f i b < L := by omega
    have hl : level i (3 * b + 1 + f i b) ≤ b := by
      simp only [level, hiA, ↓reduceIte, show (3 * b + 1 + f i b) / 3 = b by omega]
      omega
    calc s (i * L + (3 * b + 1 + f i b))
        < #{j ∈ range (m * L) | level (j / L) (j % L) ≤ b} := by
          refine card_lt_card (ssubset_iff_of_subset
            (monotone_filter_right _ fun j _ hj => ?_) |>.mpr ⟨_, mem_filter.mpr
              ⟨mem_range.mpr (index_lt (mem_range.mp (hAm hiA)) hp), ?_⟩, by simp⟩)
          · have h := Prod.Lex.toLex_lt_toLex.mp hj
            rw [index_div hp, Nat.mul_add_mod_of_lt hp] at h
            exact (h.elim le_of_lt fun h => h.1.le).trans hl
          · rwa [index_div hp, Nat.mul_add_mod_of_lt hp]
      _ ≤ ∑ i ∈ A, (3 * b + 2 + f i b) := by
          rw [← sum_congr rfl fun i _ => card_range (3 * b + 2 + f i b), ← card_sigma]
          refine card_le_card_of_injOn (fun j => ⟨j / L, j % L⟩) (fun j hj => ?_)
            fun j _ j' _ e => ?_
          · have hj := (mem_filter.mp hj).2
            have h := hf (j / L) (j % L / 3)
            dsimp only [level] at hj
            split_ifs at hj with hjA
            · refine mem_sigma.mpr ⟨hjA, mem_range.mpr ?_⟩
              dsimp only
              by_cases hb' : j % L / 3 = b
              · rw [hb'] at hj h
                omega
              · omega
            · omega
          · simp only [Sigma.mk.injEq, heq_eq_eq] at e
            rw [← Nat.div_add_mod j L, ← Nat.div_add_mod j' L, e.1, e.2]
      _ ≤ due q b := by
          rw [sum_add_distrib, sum_const, hAq, smul_eq_mul]
          exact Nat.add_le_add_left (hA b hb) _

end Selection

/-! ### Instances that use the first machine only -/

section Instances

open MultiPurposeJobShopThreeJobs (Operation opLength eligible)
open UnitFlowShopPrecedenceMakespan (Prec)
open MultiprocessorTaskFlowShopTreeLateness (ImmediatePredecessor)

-- The arcs that join `N` numbered jobs into chains of `L` consecutive jobs.
private def chainArcs (L N : ℕ) : List (ℕ × ℕ) :=
  (List.range N).flatMap fun j => if j / L = (j + 1) / L then [(j, j + 1)] else []

-- One unit job on the first machine for each listed due date, in chains of `L` consecutive jobs.
private def oneMachine (L : ℕ) (dues : List ℕ) (K : ℕ) :
    MultipurposeParallelTwoMachinesUnitChainsLateJobsInstance :=
  (((2, dues.map fun _ => [(1, [1])], K), chainArcs L dues.length), dues)

variable {m L K : ℕ} {dues : List ℕ}

private theorem mem_chainArcs {N a b : ℕ} :
    (a, b) ∈ chainArcs L N ↔ a < N ∧ a / L = (a + 1) / L ∧ b = a + 1 := by
  simp only [chainArcs, List.mem_flatMap, List.mem_range, List.mem_ite_nil_right,
    List.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, h, rfl, rfl⟩
    exact ⟨hj, h, rfl⟩
  · rintro ⟨hj, h, rfl⟩
    exact ⟨a, hj, h, rfl, rfl⟩

private theorem wellFormed_oneMachine (hN : dues.length = m * L) :
    WellFormed (oneMachine L dues K) := by
  have hlen : (oneMachine L dues K).1.1.2.1.length = dues.length := List.length_map _
  have hsucc {n : ℕ} {j k : Fin n} (h : Prec (chainArcs L dues.length) j k) : (k : ℕ) = j + 1 :=
    (mem_chainArcs.mp h).2.2
  have hlt {n : ℕ} {j k : Fin n} (h : Relation.TransGen (Prec (chainArcs L dues.length)) j k) :
      (j : ℕ) < k := by
    induction h with
    | single h => exact (hsucc h).symm ▸ Nat.lt_succ_self _
    | tail _ h ih => exact (hsucc h).symm ▸ ih.trans (Nat.lt_succ_self _)
  have hnext {n : ℕ} {j k : Fin n}
      (h : ImmediatePredecessor (chainArcs L dues.length) j k) : (k : ℕ) = j + 1 := by
    obtain ⟨c, hc, hk⟩ := Relation.TransGen.head'_iff.mp h.1
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hk with rfl | hk
    · exact hsucc hc
    · exact absurd ⟨.single hc, hk⟩ (h.2 c)
  refine ⟨⟨⟨rfl, by simp [oneMachine], by simp [oneMachine], by simp [oneMachine]⟩,
    by simp [oneMachine], ⟨fun e he => ?_, fun j h => (hlt h).false⟩, ?_, ?_⟩, hlen.symm⟩
  · obtain ⟨h₁, h₂, h₃⟩ := mem_chainArcs.mp he
    rw [hlen, h₃]
    refine ⟨h₁, ?_⟩
    rw [hN] at h₁ ⊢
    have hL : 0 < L := Nat.pos_of_ne_zero fun h => by simp [h] at h₁
    rwa [← Nat.div_lt_iff_lt_mul hL, ← h₂, Nat.div_lt_iff_lt_mul hL]
  · exact fun j a b ha hb => Fin.ext ((hnext ha).trans (hnext hb).symm)
  · exact fun j a b ha hb => Fin.ext (by have := hnext ha; have := hnext hb; omega)

-- A schedule is a one-to-one choice of start times that increase along the chains. The late jobs
-- are those that start at or after their due date.
private theorem feasible_oneMachine_iff :
    MultipurposeParallelTwoMachinesUnitChainsLateJobsFeasible (oneMachine L dues K) ↔
      ∃ s : ℕ → ℕ, Set.InjOn s (Set.Iio dues.length) ∧
        (∀ j, j + 1 < dues.length → j / L = (j + 1) / L → s j < s (j + 1)) ∧
        #{j ∈ range dues.length | dues.getD j 0 ≤ s j} ≤ K := by
  let I := (oneMachine L dues K).1.1
  have hN : I.2.1.length = dues.length := List.length_map _
  have hjob (j : Fin I.2.1.length) : I.2.1.get j = [(1, [1])] := List.getElem_map _
  have hop (t : Operation I) : (I.2.1.get t.1).get t.2 = (1, [1]) := by
    have h := List.get_mem (I.2.1.get t.1) t.2
    generalize (I.2.1.get t.1).get t.2 = o at h
    rw [hjob] at h
    exact List.mem_singleton.mp h
  have hlen (t : Operation I) : opLength I t = 1 := congrArg Prod.fst (hop t)
  have hel (t : Operation I) : eligible I t = [1] := congrArg Prod.snd (hop t)
  have hone (j : Fin I.2.1.length) : (I.2.1.get j).length = 1 := by rw [hjob]; rfl
  have hext {t t' : Operation I} (h : t.1 = t'.1) : t = t' := by
    obtain ⟨j, k⟩ := t
    obtain ⟨j', k'⟩ := t'
    obtain rfl : j = j' := h
    have := hone j
    exact congrArg (Sigma.mk j) (Fin.ext (by omega))
  let op (j : Fin I.2.1.length) : Operation I := ⟨j, 0, by rw [hone]; exact Nat.one_pos⟩
  constructor
  · rintro ⟨a, σ, ⟨ha, hov, -⟩, hprec, hlate⟩
    let s (j : ℕ) : ℕ := if h : j < I.2.1.length then σ (op ⟨j, h⟩) else 0
    have hs {j : ℕ} (h : j < I.2.1.length) : s j = σ (op ⟨j, h⟩) := dite_eq_left h
    refine ⟨s, fun j hj j' hj' e => ?_, fun j hj h => ?_,
      (card_le_card_of_surjOn (fun t => t.1) fun j hj => ?_).trans hlate⟩
    · rw [Set.mem_Iio, ← hN] at hj hj'
      by_contra hne
      have ha (t : Operation I) : a t = 1 := List.mem_singleton.mp (hel t ▸ ha t)
      have h := hov (op ⟨j, hj⟩) (op ⟨j', hj'⟩)
        (fun h => hne (congrArg (fun t : Operation I => (t.1 : ℕ)) h))
        ((ha _).trans (ha _).symm) (by rw [hlen]; exact Nat.one_pos)
        (by rw [hlen]; exact Nat.one_pos)
      rw [hlen, hlen, ← hs, ← hs] at h
      omega
    · rw [← hN] at hj
      have h := hprec (op ⟨j, by omega⟩) (op ⟨j + 1, hj⟩)
        (mem_chainArcs.mpr ⟨by rw [← hN]; exact Nat.lt_of_succ_lt hj, h, rfl⟩)
      rw [hlen, ← hs, ← hs] at h
      exact h
    · obtain ⟨hj, hd⟩ := mem_filter.mp hj
      rw [mem_range, ← hN] at hj
      refine ⟨op ⟨j, hj⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      rw [hlen, ← hs]
      exact Nat.lt_succ_of_le hd
  · rintro ⟨s, hinj, hprec, hlate⟩
    have hj (t : Operation I) : (t.1 : ℕ) < dues.length := hN ▸ t.1.isLt
    refine ⟨fun _ => 1, fun t => s t.1, ⟨fun t => by rw [hel]; exact List.mem_singleton_self 1,
      fun t t' hne _ _ _ => ?_, fun j k k' h => ?_⟩, fun t t' h => ?_,
      (card_le_card_of_injOn (fun t => t.1) (fun t ht => ?_) fun t _ t' _ h => ?_).trans hlate⟩
    · rw [hlen, hlen]
      have : s t.1 ≠ s t'.1 := fun h => hne (hext (Fin.ext (hinj (hj t) (hj t') h)))
      dsimp only
      omega
    · have h' : k'.1 < 1 := hone j ▸ k'.isLt
      omega
    · obtain ⟨-, hdiv, h⟩ := mem_chainArcs.mp h
      rw [hlen]
      dsimp only
      rw [h]
      exact hprec _ (h ▸ hj t') hdiv
    · have h := (mem_filter.mp ht).2
      rw [hlen] at h
      exact mem_filter.mpr ⟨mem_range.mpr (hj t), Nat.lt_succ_iff.mp h⟩
    · exact hext (Fin.ext h)

end Instances

/-! ### Due dates from a list of conflicts -/

section Conflicts

-- The due dates of the three jobs of chain `i` for the `b`-th conflict `c`, with `cb = (c, b)`.
private def slot (q i : ℕ) (cb : (ℕ × ℕ) × ℕ) : List ℕ :=
  if i = cb.1.1 ∨ i = cb.1.2 then [0, 0, due q cb.2] else [0, due q cb.2, 0]

private def dueDates (is : List ℕ) (q : ℕ) (C : List (ℕ × ℕ)) : List ℕ :=
  is.flatMap fun i => C.zipIdx.flatMap (slot q i)

-- The instance for the choice of `q` of the listed chains, no two of them in conflict.
private def selection (is : List ℕ) (q : ℕ) (C : List (ℕ × ℕ)) :
    MultipurposeParallelTwoMachinesUnitChainsLateJobsInstance :=
  oneMachine (3 * C.length) (dueDates is q C) ((dueDates is q C).length - q * C.length)

-- `1` if chain `i` takes part in the `b`-th conflict, and `0` otherwise.
private def hit (C : List (ℕ × ℕ)) (i b : ℕ) : ℕ :=
  if i = (C.getD b (0, 0)).1 ∨ i = (C.getD b (0, 0)).2 then 1 else 0

private theorem hit_le (C : List (ℕ × ℕ)) (i b : ℕ) : hit C i b ≤ 1 := by
  unfold hit
  split <;> omega

-- The entry at place `p` of the `i`-th block, when all blocks have the length `L`.
private theorem getD_flatMap {α : Type} {g : α → List ℕ} {L p : ℕ} (hp : p < L) :
    ∀ {l : List α} {i : ℕ}, (∀ a ∈ l, (g a).length = L) → (hi : i < l.length) →
      (l.flatMap g).getD (i * L + p) 0 = (g l[i]).getD p 0
  | a :: l, 0, hL, _ => by
    rw [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero,
      List.getD_append _ _ _ _ (by rwa [hL a List.mem_cons_self])]
  | a :: l, i + 1, hL, hi => by
    have ha := hL a List.mem_cons_self
    rw [List.flatMap_cons, List.getElem_cons_succ, Nat.succ_mul,
      List.getD_append_right _ _ _ _ (by omega), ha,
      show i * L + L + p - L = i * L + p by omega]
    exact getD_flatMap hp (fun a h => hL a (List.mem_cons_of_mem _ h)) _

variable {m q : ℕ} {C : List (ℕ × ℕ)}

private theorem length_slot (i : ℕ) (cb : (ℕ × ℕ) × ℕ) : (slot q i cb).length = 3 := by
  unfold slot
  split <;> rfl

private theorem length_slots (i : ℕ) : (C.zipIdx.flatMap (slot q i)).length = 3 * C.length := by
  rw [List.length_flatMap_of_const_length _ _ fun cb _ => length_slot i cb, List.length_zipIdx]

private theorem length_dueDates : (dueDates (List.range m) q C).length = m * (3 * C.length) := by
  rw [dueDates, List.length_flatMap_of_const_length _ _ fun i _ => length_slots i,
    List.length_range, mul_comm]

private theorem getD_dueDates {i b r : ℕ} (hi : i < m) (hb : b < C.length) (hr : r < 3) :
    (dueDates (List.range m) q C).getD (i * (3 * C.length) + (b * 3 + r)) 0 =
      if r = 1 + hit C i b then due q b else 0 := by
  rw [dueDates, getD_flatMap (by omega) (fun i _ => length_slots i) (by simpa using hi),
    List.getElem_range, getD_flatMap hr (fun cb _ => length_slot i cb) (by simpa using hb),
    List.getElem_zipIdx, hit, List.getD_eq_getElem _ _ hb, slot]
  split <;> interval_cases r <;> simp

-- The job of chain `i` that has its `b`-th due date.
private theorem getD_dueDates_hit {i b : ℕ} (hi : i < m) (hb : b < C.length) :
    (dueDates (List.range m) q C).getD (i * (3 * C.length) + (3 * b + 1 + hit C i b)) 0 =
      due q b := by
  have := hit_le C i b
  rw [Nat.mul_comm 3 b, Nat.add_assoc, getD_dueDates hi hb (by omega), ite_eq_left rfl]

-- All other jobs have the due date `0`.
private theorem exists_of_getD_dueDates_pos {j : ℕ} (hj : j < m * (3 * C.length))
    (h : 0 < (dueDates (List.range m) q C).getD j 0) :
    ∃ i < m, ∃ b < C.length, i * (3 * C.length) + (3 * b + 1 + hit C i b) = j := by
  have hC : 0 < 3 * C.length := Nat.pos_of_ne_zero fun h => by simp [h] at hj
  have hi := (Nat.div_lt_iff_lt_mul hC).mpr hj
  have hb : j % (3 * C.length) / 3 < C.length :=
    Nat.div_lt_of_lt_mul (Nat.mod_lt _ hC)
  have he : j / (3 * C.length) * (3 * C.length) +
      (j % (3 * C.length) / 3 * 3 + j % (3 * C.length) % 3) = j := by
    rw [Nat.div_add_mod', Nat.div_add_mod']
  rw [← he, getD_dueDates hi hb (Nat.mod_lt _ (by omega))] at h
  split at h
  · exact ⟨_, hi, _, hb, by omega⟩
  · exact absurd h (lt_irrefl 0)

-- The instance is feasible exactly when some `q` of the `m` chains are free of conflicts.
private theorem feasible_selection_iff (hC : 0 < C.length) (hqm : q ≤ m) :
    MultipurposeParallelTwoMachinesUnitChainsLateJobsFeasible (selection (List.range m) q C) ↔
      ∃ A ⊆ range m, #A = q ∧ ∀ b < C.length, ∑ i ∈ A, hit C i b ≤ 1 := by
  rw [selection, feasible_oneMachine_iff, length_dueDates]
  -- At least `q * C.length` jobs must be on time.
  have hq : q * C.length ≤ m * (3 * C.length) := Nat.mul_le_mul hqm (by omega)
  have on_time (s : ℕ → ℕ) :
      #{j ∈ range (m * (3 * C.length)) | (dueDates (List.range m) q C).getD j 0 ≤ s j} ≤
          m * (3 * C.length) - q * C.length ↔
        q * C.length ≤
          #{j ∈ range (m * (3 * C.length)) | s j < (dueDates (List.range m) q C).getD j 0} := by
    have := card_filter_add_card_filter_not (s := range (m * (3 * C.length)))
      fun j => s j < (dueDates (List.range m) q C).getD j 0
    simp only [not_lt, card_range] at this
    omega
  simp only [on_time]
  constructor
  · rintro ⟨s, hinj, hs, hon⟩
    refine exists_selection hC le_rfl (hit_le C) hinj hs (hon.trans ?_)
    rw [← card_sigma]
    refine (card_le_card fun j hj => ?_).trans (card_image_le (f := fun bi : (_ : ℕ) × ℕ =>
      bi.2 * (3 * C.length) + (3 * bi.1 + 1 + hit C bi.2 bi.1)))
    obtain ⟨hj, hd⟩ := mem_filter.mp hj
    obtain ⟨i, hi, b, hb, rfl⟩ :=
      exists_of_getD_dueDates_pos (mem_range.mp hj) (Nat.zero_lt_of_lt hd)
    rw [getD_dueDates_hit hi hb] at hd
    exact mem_image.mpr ⟨⟨b, i⟩, mem_sigma.mpr
      ⟨mem_range.mpr hb, mem_filter.mpr ⟨mem_range.mpr hi, hd⟩⟩, rfl⟩
  · rintro ⟨A, hAm, hAq, hA⟩
    obtain ⟨s, hinj, hs, hdue⟩ := exists_schedule le_rfl (hit_le C) hAm hAq hA
    refine ⟨s, hinj, hs, (show q * C.length = #(A ×ˢ range C.length) by
      rw [card_product, hAq, card_range]).trans_le ?_⟩
    have hp (i : ℕ) {b : ℕ} (hb : b < C.length) : 3 * b + 1 + hit C i b < 3 * C.length := by
      have := hit_le C i b
      omega
    refine card_le_card_of_injOn
      (fun ib => ib.1 * (3 * C.length) + (3 * ib.2 + 1 + hit C ib.1 ib.2))
      (fun ib hib => ?_) fun ib hib ib' hib' e => ?_
    · obtain ⟨hi, hb⟩ := mem_product.mp hib
      have hi' := mem_range.mp (hAm hi)
      have hb := mem_range.mp hb
      refine mem_filter.mpr ⟨mem_range.mpr (index_lt hi' (hp _ hb)), ?_⟩
      rw [getD_dueDates_hit hi' hb]
      exact hdue _ hi _ hb
    · have hb := mem_range.mp (mem_product.mp hib).2
      have hb' := mem_range.mp (mem_product.mp hib').2
      have h₁ := congrArg (· / (3 * C.length)) e
      have h₂ := congrArg (· % (3 * C.length)) e
      simp only [index_div (hp _ hb), index_div (hp _ hb'), Nat.mul_add_mod_of_lt (hp _ hb),
        Nat.mul_add_mod_of_lt (hp _ hb')] at h₁ h₂
      have := hit_le C ib.1 ib.2
      have := hit_le C ib'.1 ib'.2
      exact Prod.ext h₁ (by omega)

end Conflicts

/-! ### The conflicts of a graph

Chain `3 * v + k` stands for the choice of the color `k` for the vertex `v`. -/

section Coloring

open Cslib.Complexity.Karp (ColProper)

-- Two colors of one vertex `v < V`, and one color at both ends of an edge.
private def conflicts (V : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ((List.range V).flatMap fun v => [(0, 1), (0, 2), (1, 2)].map fun k =>
    (3 * v + k.1, 3 * v + k.2)) ++
  es.flatMap fun e => (List.range 3).map fun k => (3 * e.1 + k, 3 * e.2 + k)

variable {V : ℕ} {es : List (ℕ × ℕ)}

private theorem mem_conflicts {c : ℕ × ℕ} :
    c ∈ conflicts V es ↔ (∃ v < V, ∃ k l, k < l ∧ l < 3 ∧ c = (3 * v + k, 3 * v + l)) ∨
      ∃ e ∈ es, ∃ k < 3, c = (3 * e.1 + k, 3 * e.2 + k) := by
  have h (v : ℕ) : (∃ k l, k < l ∧ l < 3 ∧ c = (3 * v + k, 3 * v + l)) ↔
      ∃ k ∈ [(0, 1), (0, 2), (1, 2)], (3 * v + k.1, 3 * v + k.2) = c := by
    constructor
    · rintro ⟨k, l, hkl, hl, rfl⟩
      exact ⟨(k, l), by interval_cases l <;> interval_cases k <;> decide, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k.1, k.2, by revert k; decide, by revert k; decide, rfl⟩
  simp only [conflicts, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, h, eq_comm]

private theorem sum_hit_le_one {C : List (ℕ × ℕ)} {A : Finset ℕ} :
    (∀ b < C.length, ∑ i ∈ A, hit C i b ≤ 1) ↔ ∀ c ∈ C, c.1 ∈ A → c.2 ∈ A → c.1 = c.2 := by
  simp only [hit, ← card_filter, card_le_one, mem_filter, List.forall_mem_iff_getElem]
  refine forall₂_congr fun b hb => ?_
  rw [List.getD_eq_getElem _ _ hb]
  constructor
  · exact fun h h₁ h₂ => h _ ⟨h₁, .inl rfl⟩ _ ⟨h₂, .inr rfl⟩
  · rintro h i ⟨hi, rfl | rfl⟩ j ⟨hj, rfl | rfl⟩
    exacts [rfl, h hi hj, (h hj hi).symm, rfl]

-- Some `V` of the `3 * V` chains are free of conflicts exactly when the graph is 3-colorable.
private theorem exists_selection_iff_colProper
    (hes : ∀ e ∈ es, e.1 < V ∧ e.2 < V ∧ e.1 ≠ e.2) :
    (∃ A ⊆ range (3 * V), #A = V ∧
      ∀ b < (conflicts V es).length, ∑ i ∈ A, hit (conflicts V es) i b ≤ 1) ↔
      ∃ c, ColProper c es := by
  simp only [sum_hit_le_one]
  constructor
  · rintro ⟨A, hAm, hAV, hA⟩
    have hlt {i j : ℕ} (hi : i ∈ A) (hj : j ∈ A) (h : i / 3 = j / 3) : ¬ i < j := fun hij => by
      have := mem_range.mp (hAm hi)
      have h' := hA (3 * (i / 3) + i % 3, 3 * (i / 3) + j % 3) (mem_conflicts.mpr
        (.inl ⟨i / 3, by omega, i % 3, j % 3, by omega, by omega, rfl⟩))
      dsimp only at h'
      rw [Nat.div_add_mod, h, Nat.div_add_mod] at h'
      exact hij.ne (h' hi hj)
    -- Each vertex has exactly one chosen color.
    have himage : A.image (· / 3) = range V := by
      refine eq_of_subset_of_card_le (image_subset_iff.mpr fun i hi => ?_) ?_
      · have := mem_range.mp (hAm hi)
        exact mem_range.mpr (by omega)
      · rw [card_range, card_image_of_injOn fun i hi j hj h =>
          le_antisymm (not_lt.mp (hlt hj hi h.symm)) (not_lt.mp (hlt hi hj h)), hAV]
    have hcol (v : ℕ) : ∃ k : Fin 3, v < V → 3 * v + k ∈ A := by
      by_cases hv : v < V
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp (himage ▸ mem_range.mpr hv)
        exact ⟨⟨i % 3, Nat.mod_lt _ (by omega)⟩, fun _ => by simpa [Nat.div_add_mod] using hi⟩
      · exact ⟨0, fun h => absurd h hv⟩
    choose c hc using hcol
    refine ⟨c, fun e he h => ?_⟩
    obtain ⟨h₁, h₂, hne⟩ := hes e he
    have := hA _ (mem_conflicts.mpr (.inr ⟨e, he, c e.1, (c e.1).isLt, rfl⟩)) (hc _ h₁)
      (by simpa only [h] using hc _ h₂)
    dsimp only at this
    omega
  · rintro ⟨c, hc⟩
    have hA {i : ℕ} (hi : i ∈ (range V).image fun v => 3 * v + (c v : ℕ)) :
        i / 3 < V ∧ i % 3 = c (i / 3) := by
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hi
      have hv' : (3 * v + (c v : ℕ)) / 3 = v := by omega
      rw [hv']
      exact ⟨mem_range.mp hv, by omega⟩
    refine ⟨(range V).image fun v => 3 * v + (c v : ℕ), fun i hi => mem_range.mpr ?_, ?_, ?_⟩
    · have := (hA hi).1
      omega
    · rw [card_image_of_injective _ fun v w h => ?_, card_range]
      omega
    · intro d hd h₁ h₂
      have h₁ := (hA h₁).2
      have h₂ := (hA h₂).2
      rcases mem_conflicts.mp hd with ⟨v, -, k, l, hkl, hl, rfl⟩ | ⟨e, he, k, hk, rfl⟩
      · dsimp only at h₁ h₂
        rw [show (3 * v + k) / 3 = v by omega] at h₁
        rw [show (3 * v + l) / 3 = v by omega] at h₂
        omega
      · dsimp only at h₁ h₂
        rw [show (3 * e.1 + k) / 3 = e.1 by omega] at h₁
        rw [show (3 * e.2 + k) / 3 = e.2 by omega] at h₂
        exact absurd (Fin.ext (by omega)) (hc e he)

end Coloring

/-! ### Polynomial time -/

section PolyTime

open Cslib.Complexity.PolynomialEncoding
open PolyRaw (pair fst snd snd_fst snd_snd const natAdd natMul natDiv natSub natEq singleton cons
  listMap listFlatMap listFlatMapIdx rangeLength)

private theorem polyConflicts :
    PolyRaw fun x : List Bool × List (ℕ × ℕ) => conflicts x.1.length x.2 := by
  have hv : PolyRaw fun y : (List Bool × List (ℕ × ℕ)) × ℕ =>
      [(0, 1), (0, 2), (1, 2)].map fun k => (3 * y.2 + k.1, 3 * y.2 + k.2) :=
    listMap (f := fun (y : (List Bool × List (ℕ × ℕ)) × ℕ) (k : ℕ × ℕ) =>
      (3 * y.2 + k.1, 3 * y.2 + k.2)) (const _)
      (pair (natAdd (natMul (const 3) (fst.comp snd)) snd_fst)
        (natAdd (natMul (const 3) (fst.comp snd)) snd_snd))
  have he : PolyRaw fun y : (List Bool × List (ℕ × ℕ)) × (ℕ × ℕ) =>
      (List.range 3).map fun k => (3 * y.2.1 + k, 3 * y.2.2 + k) :=
    listMap (f := fun (y : (List Bool × List (ℕ × ℕ)) × (ℕ × ℕ)) (k : ℕ) =>
      (3 * y.2.1 + k, 3 * y.2.2 + k)) (const _)
      (pair (natAdd (natMul (const 3) (fst.comp snd_fst)) snd)
        (natAdd (natMul (const 3) (fst.comp snd_snd)) snd))
  exact (listFlatMap (fst.comp rangeLength) hv).append (listFlatMap snd he)

private theorem polySlot : PolyRaw fun x : (ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => slot x.1.1 x.1.2 x.2 := by
  have hi : PolyRaw fun x : (ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => x.1.2 := fst.comp snd
  have hd : PolyRaw fun x : (ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => due x.1.1 x.2.2 :=
    natAdd (natMul (fst.comp fst) (natAdd (natMul (const 3) snd_snd) (const 2))) (const 1)
  have ht := PolyRaw.boolOp or ((pair hi (snd_fst.comp fst)).comp natEq)
    ((pair hi (snd_fst.comp snd)).comp natEq)
  exact (PolyRaw.ite ht (cons (const 0) (cons (const 0) (singleton hd)))
    (cons (const 0) (cons hd (singleton (const 0))))).congr fun x => by simp [slot]

private theorem polyDueDates :
    PolyRaw fun x : List ℕ × ℕ × List (ℕ × ℕ) => dueDates x.1 x.2.1 x.2.2 :=
  listFlatMap (f := fun (x : List ℕ × ℕ × List (ℕ × ℕ)) i =>
    x.2.2.zipIdx.flatMap (slot x.2.1 i)) fst
    (listFlatMapIdx (h := fun y : (List ℕ × ℕ × List (ℕ × ℕ)) × ℕ => y.1.2.2)
      (f := fun y cb => slot y.1.2.1 y.2 cb) (fst.comp snd_snd)
      ((pair (pair (fst.comp (fst.comp snd_fst)) (fst.comp snd)) snd).comp polySlot))

private theorem polyChainArcs : PolyRaw fun x : ℕ × List ℕ => chainArcs x.1 x.2.length :=
  listFlatMap (h := fun x : ℕ × List ℕ => List.range x.2.length) (snd.comp rangeLength)
    ((PolyRaw.ite ((pair (natDiv snd (fst.comp fst))
      (natDiv (natAdd snd (const 1)) (fst.comp fst))).comp natEq)
        (singleton (pair snd (natAdd snd (const 1)))) PolyRaw.nil).congr fun x => by simp)

private theorem polySelection :
    PolyRaw fun x : List ℕ × ℕ × List (ℕ × ℕ) => selection x.1 x.2.1 x.2.2 := by
  have hT := snd_snd.comp PolyRaw.length (f := fun x : List ℕ × ℕ × List (ℕ × ℕ) => x.2.2)
  exact pair (pair (pair (const 2) (pair (listMap (f := fun _ _ => [(1, [1])]) polyDueDates
    (const _)) (natSub (polyDueDates.comp PolyRaw.length) (natMul snd_fst hT))))
      ((pair (natMul (const 3) hT) polyDueDates).comp polyChainArcs)) polyDueDates

-- The instance of an edge list whose endpoints are below the length of `w`.
private def fromGraph (w : List Bool) (es : List (ℕ × ℕ)) :
    MultipurposeParallelTwoMachinesUnitChainsLateJobsInstance :=
  selection (List.range (3 * w.length)) w.length (conflicts w.length es)

private theorem polyFromGraph :
    PolyRaw fun x : List Bool × List (ℕ × ℕ) => fromGraph x.1 x.2 := by
  have hm : PolyRaw fun x : List Bool × List (ℕ × ℕ) => List.range (3 * x.1.length) :=
    (((fst.append fst).append fst).comp rangeLength).congr fun x => by
      rw [List.length_append, List.length_append]
      congr 1
      omega
  exact (pair hm (pair (fst.comp PolyRaw.length) polyConflicts)).comp polySelection

end PolyTime

/-! ### The reduction -/

open BitstringEncoding
open Cslib.Complexity.Karp (ColProper encodeE reduceCol isPolyTime_reduceCol
  satDec_eq_col3Dec_reduceCol colorable_iff_exists_colProper)
open Cslib.Complexity.PolynomialEncoding (PolyRaw)
open Cslib.Complexity.PolynomialEncoding.FrameLoop (polyPack)
open GraphColoring (GraphColoringInstance graphColoringDec)
open GraphColoring.Hardness GraphColoring.Transducer
open KeyTheorems.PHCollapse (polyEncode)

private theorem fromGraph_correct {w : List Bool} {es : List (ℕ × ℕ)} (hw : w ≠ [])
    (hes : ∀ e ∈ es, e.1 < w.length ∧ e.2 < w.length ∧ e.1 ≠ e.2) :
    WellFormed (fromGraph w es) ∧
        MultipurposeParallelTwoMachinesUnitChainsLateJobsFeasible (fromGraph w es) ↔
      ∃ c, ColProper c es := by
  have hC : 0 < (conflicts w.length es).length := List.length_pos_of_mem (mem_conflicts.mpr
    (.inl ⟨0, List.length_pos_iff.mpr hw, 0, 1, by omega, by omega, rfl⟩))
  have hwf : WellFormed (fromGraph w es) := wellFormed_oneMachine length_dueDates
  rw [and_iff_right hwf, fromGraph, feasible_selection_iff hC (by omega),
    exists_selection_iff_colProper hes]

-- The left-hand side is the number of vertices of `GraphColoring.Hardness.target n es`.
private theorem le_length_encodeE (n : ℕ) {es : List (ℕ × ℕ)} (hes : ∀ e ∈ es, e.1 ≠ e.2) :
    n + 3 * es.length ≤ (encodeE n es).length := by
  induction es with
  | nil => simp [encodeE]
  | cons e es ih =>
    have he := hes e List.mem_cons_self
    have := ih fun e h => hes e (List.mem_cons_of_mem _ h)
    simp only [encodeE, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_replicate, List.length_nil] at this ⊢
    omega

/-- **SAT reduces to MPM PARALLEL MACHINES `PMPM2|chains; pᵢ = 1|ΣUᵢ`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust's classification ("Single-machine
problem": Lenstra and Rinnooy Kan (1980), `1|chains;p_i=1|ΣU_i`); Brucker (2007), Chapter 10
(model). -/
public theorem satDec_polyManyOneRed_multipurposeParallelTwoMachinesUnitChainsLateJobs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multipurposeParallelTwoMachinesUnitChainsLateJobsDec := by
  have hpoly : PolyRaw fun x : List Bool × GraphColoringInstance => fromGraph x.1 x.2.2.1 :=
    (PolyRaw.pair PolyRaw.fst (PolyRaw.snd.comp PolyRaw.snd_fst)).comp polyFromGraph
  obtain ⟨F, hF, henc⟩ := hpoly
  refine ⟨fun x => F (delimit (bitEncode (reduceCol x)) ++ convF (reduceCol x)),
    (isPolyTime_reduceCol.comp (polyPack polyEncode isPolyTime_convF)).comp hF, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hlen := le_length_encodeE n fun e he => (hb e he).2.2
  -- `gad n es` is the edge list of the instance `target n es` of GRAPH COLORING.
  have hgad : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 :=
    fun e he => have h := (gad_good n es n le_rfl hb').2 e he
      ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩
  dsimp only
  rw [satDec_eq_col3Dec_reduceCol, hx, convF_encodeE, ← graphColoringDec_target hb,
    ← PolyRaw.encode_pair, henc]
  simp only [graphColoringDec, multipurposeParallelTwoMachinesUnitChainsLateJobsDec,
    bitDecode_bitEncode]
  refine decide_eq_decide.mpr ?_
  rw [and_iff_right (wellFormed_target hb')]
  refine (colorable_iff_exists_colProper hgad).trans (fromGraph_correct (by simp [encodeE])
    fun e he => ?_).symm
  obtain ⟨h₁, h₂, h₃⟩ := hgad e he
  exact ⟨h₁.trans_le hlen, h₂.trans_le hlen, h₃⟩

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsLateJobs
