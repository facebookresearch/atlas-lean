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

import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.OfFn

/-!
# Two-machine multipurpose scheduling with unit jobs and chains belongs to NP

This module proves `multipurposeParallelTwoMachinesUnitChainsLateJobs_mem_NP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsLateJobs

section Helpers

open MultiPurposeJobShopThreeJobs (Operation opLength IsMPMJobShopSchedule eligible MPMWellFormed)
open UnitFlowShopPrecedenceMakespan (Prec PrecWellFormed)
open MultiprocessorTaskFlowShopTreeLateness (ImmediatePredecessor)
open MultipurposeParallelTwoMachinesUnitChainsMakespan (IsChains)
open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.Decoded
open Cslib.Complexity.PolynomialEncoding.FrameLoop

private abbrev Bits := List Bool
private abbrev Instance := MultipurposeParallelTwoMachinesUnitChainsLateJobsInstance
-- Machine, start time, late-job rank, and reachable vertices.
private abbrev Row := ℕ × ℕ × ℕ × List ℕ
-- The indices `0, …, n`, which the loops over the `n` jobs run through, and one row per job.
private abbrev Certificate := List ℕ × List Row

private abbrev row (c : Certificate) (j : ℕ) : Row := c.2.getD j (0, 0, 0, [])
private abbrev reach (c : Certificate) (j : ℕ) : List ℕ := (row c j).2.2.2
private abbrev tardy (i : Instance) (c : Certificate) (j : ℕ) : Prop :=
  ¬ (row c j).2.1 < i.2.getD j 0

-- The rows list `k` as reachable from `j`, and not through another vertex.
private def covers (c : Certificate) (j k : ℕ) : Prop :=
  k ∈ reach c j ∧ ¬ ∃ l ∈ reach c j, k ∈ reach c l

-- The checks of one job. Each row lists the vertices reachable by one or more arcs. Start times
-- increase from a job to each vertex in its row, so the recursive reachability equation, one half
-- of which is checked here and the other for each arc in `check`, has only one solution.
private def jobCheck (i : Instance) (c : Certificate) (j : ℕ) : Prop :=
  ((i.1.1.2.1.getD j []).length = 1 ∧ ∀ o ∈ i.1.1.2.1.getD j [],
    o.1 = 1 ∧ (row c j).1 ∈ o.2 ∧ ∀ m ∈ o.2, 0 < m ∧ m < 3) ∧
  (tardy i c j → (row c j).2.2.1 < i.1.1.2.2) ∧
  ∀ k ∈ reach c j, k < i.1.1.2.1.length ∧ (row c j).2.1 < (row c k).2.1 ∧
    ∃ e ∈ i.1.2, e.1 = j ∧ (k = e.2 ∨ k ∈ reach c e.2)

private def pairCheck (i : Instance) (c : Certificate) (j k : ℕ) : Prop :=
  j ≠ k → ((row c j).1 = (row c k).1 → (row c j).2.1 ≠ (row c k).2.1) ∧
    (tardy i c j → tardy i c k → (row c j).2.2.1 ≠ (row c k).2.2.1)

private def chainCheck (c : Certificate) (j k l : ℕ) : Prop :=
  (covers c j k ∧ covers c j l) ∨ (covers c k j ∧ covers c l j) → k = l

private def check (i : Instance) (c : Certificate) : Prop :=
  (i.1.1.1 = 2 ∧ i.2.length = i.1.1.2.1.length) ∧
  (∀ e ∈ i.1.2, (e.1 < i.1.1.2.1.length ∧ e.2 < i.1.1.2.1.length) ∧
    e.2 ∈ reach c e.1 ∧ ∀ k ∈ reach c e.2, k ∈ reach c e.1) ∧
  Every c.1 i.1.1.2.1.length fun j => jobCheck i c j ∧
    Every c.1 i.1.1.2.1.length fun k => pairCheck i c j k ∧
      Every c.1 i.1.1.2.1.length fun l => chainCheck c j k l

section Tests

variable {Γ : Type} [BitstringEncoding Γ] {j k l : Γ → ℕ}

private lemma readRow {c : Γ → Certificate} (hc : Readable c) (hj : Readable j) :
    Readable fun x => row (c x) (j x) :=
  hc.snd.get hj _

private lemma testReach {c : Γ → Certificate} (hc : Readable c) (hj : Readable j)
    (hk : Readable k) : Test fun x => k x ∈ reach (c x) (j x) :=
  Test.mem hk (readRow hc hj).snd.snd.snd

private lemma testTardy {i : Γ → Instance} {c : Γ → Certificate} (hi : Readable i)
    (hc : Readable c) (hj : Readable j) : Test fun x => tardy (i x) (c x) (j x) :=
  (Test.lt (readRow hc hj).snd.fst (hi.snd.get hj 0)).not

private lemma testCovers {c : Γ → Certificate} (hc : Readable c) (hj : Readable j)
    (hk : Readable k) : Test fun x => covers (c x) (j x) (k x) :=
  (testReach hc hj hk).and (Test.ex (readRow hc hj).snd.snd.snd
    (testReach hc.lift Readable.input.snd hk.lift)).not

private lemma testJob {i : Γ → Instance} {c : Γ → Certificate} (hi : Readable i)
    (hc : Readable c) (hj : Readable j) : Test fun x => jobCheck (i x) (c x) (j x) := by
  have ho := hi.fst.fst.snd.fst.get hj []
  have hr := readRow hc hj
  have hu {α : Type} [BitstringEncoding α] : Readable fun x : Γ × α => x.2 := Readable.input.snd
  refine ((Test.eq ho.len (.const 1)).and (Test.all ho ((Test.eq hu.fst (.const 1)).and
    ((Test.mem hr.fst.lift hu.snd).and (Test.all hu.snd
      ((Test.lt (.const 0) Readable.input.snd).and
        (Test.lt Readable.input.snd (.const 3)))))))).and
    (((testTardy hi hc hj).imp (Test.lt hr.snd.snd.fst hi.fst.fst.snd.snd)).and
      (Test.all hr.snd.snd.snd ((Test.lt hu hi.fst.fst.snd.fst.len.lift).and
        ((Test.lt hr.snd.fst.lift (readRow hc.lift hu).snd.fst).and
          (Test.ex hi.fst.snd.lift ((Test.eq Readable.input.snd.fst hj.lift.lift).and
            ((Test.eq hu.lift Readable.input.snd.snd).or
              (testReach hc.lift.lift Readable.input.snd.snd hu.lift))))))))

private lemma testPair {i : Γ → Instance} {c : Γ → Certificate} (hi : Readable i)
    (hc : Readable c) (hj : Readable j) (hk : Readable k) :
    Test fun x => pairCheck (i x) (c x) (j x) (k x) := by
  have hu := readRow hc hj
  have hv := readRow hc hk
  exact (Test.eq hj hk).not.imp
    (((Test.eq hu.fst hv.fst).imp (Test.eq hu.snd.fst hv.snd.fst).not).and
      ((testTardy hi hc hj).imp ((testTardy hi hc hk).imp
        (Test.eq hu.snd.snd.fst hv.snd.snd.fst).not)))

private lemma testChain {c : Γ → Certificate} (hc : Readable c) (hj : Readable j)
    (hk : Readable k) (hl : Readable l) :
    Test fun x => chainCheck (c x) (j x) (k x) (l x) :=
  (((testCovers hc hj hk).and (testCovers hc hj hl)).or
    ((testCovers hc hk hj).and (testCovers hc hl hj))).imp (Test.eq hk hl)

private lemma testCheck : Test fun q : Instance × Certificate => check q.1 q.2 := by
  have hi : Readable fun q : Instance × Certificate => q.1 := Readable.input.fst
  have hc : Readable fun q : Instance × Certificate => q.2 := Readable.input.snd
  have hn := hi.fst.fst.snd.fst.len
  have he : Readable fun q : (Instance × Certificate) × ℕ × ℕ => q.2 := Readable.input.snd
  exact ((Test.eq hi.fst.fst.fst (.const 2)).and (Test.eq hi.snd.len hn)).and
    ((Test.all hi.fst.snd (((Test.lt he.fst hn.lift).and (Test.lt he.snd hn.lift)).and
      ((testReach hc.lift he.fst he.snd).and (Test.all (readRow hc.lift he.snd).snd.snd.snd
        (testReach hc.lift.lift he.fst.lift Readable.input.snd))))).and
    (Test.every hc.fst hn ((testJob hi.lift hc.lift Readable.input.snd).and
      (Test.every hc.fst.lift hn.lift
        ((testPair hi.lift.lift hc.lift.lift Readable.input.fst.snd Readable.input.snd).and
          (Test.every hc.fst.lift.lift hn.lift.lift (testChain hc.lift.lift.lift
            Readable.input.fst.fst.snd Readable.input.fst.snd Readable.input.snd)))))))

end Tests

private abbrev Job (i : Instance) := Fin i.1.1.2.1.length

private def JobData (i : Instance) (a : Job i → ℕ) : Prop :=
  i.1.1.1 = 2 ∧ ∀ j : Job i, (i.1.1.2.1.get j).length = 1 ∧
    ∀ o ∈ i.1.1.2.1.get j, o.1 = 1 ∧ a j ∈ o.2 ∧ ∀ m ∈ o.2, 0 < m ∧ m < 3

private abbrev onTime (i : Instance) (t : Job i → ℕ) (j : Job i) : Prop :=
  t j < i.2.getD j 0

private def Late (i : Instance) (t : Job i → ℕ) :
    Finset (Job i) :=
  Finset.univ.filter fun j => ¬ onTime i t j

private structure Schedule (i : Instance) (a t : Job i → ℕ) : Prop where
  data : JobData i a
  dates : i.2.length = i.1.1.2.1.length
  bounds : ∀ e ∈ i.1.2, e.1 < i.1.1.2.1.length ∧ e.2 < i.1.1.2.1.length
  separate : ∀ j k, j ≠ k → a j = a k → t j ≠ t k
  precedence : ∀ j k, Prec i.1.2 j k → t j < t k
  chains : IsChains i.1
  budget : (Late i t).card ≤ i.1.1.2.2

private def operation {i : Instance}
    (hu : ∀ j : Job i, (i.1.1.2.1.get j).length = 1) : Job i ≃ Operation i.1.1 where
  toFun j := ⟨j, ⟨0, by rw [hu j]; decide⟩⟩
  invFun t := t.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨j, k⟩
    change (⟨j, _⟩ : Operation i.1.1) = ⟨j, k⟩
    apply congrArg (fun o : Fin (i.1.1.2.1.get j).length => (⟨j, o⟩ : Operation i.1.1))
    apply Fin.ext
    have hk : k.val < 1 := Nat.lt_of_lt_of_eq k.isLt (hu j)
    change 0 = k.val
    omega

private lemma no_cycle {i : Instance} {t : Job i → ℕ}
    (h : ∀ j k, Prec i.1.2 j k → t j < t k) {j k : Job i}
    (p : Relation.TransGen (Prec i.1.2) j k) : t j < t k := by
  induction p with
  | single e => exact h _ _ e
  | tail _ e ih => exact ih.trans (h _ _ e)

private lemma late_card {i : Instance} {t : Job i → ℕ}
    (hu : ∀ j : Job i, (i.1.1.2.1.get j).length = 1)
    (hl : ∀ o : Operation i.1.1, opLength i.1.1 o = 1) :
    (Finset.univ.filter fun o : Operation i.1.1 =>
      i.2.getD o.1 0 < t o.1 + opLength i.1.1 o).card = (Late i t).card := by
  classical
  have hmap : ((Late i t).map (operation hu).toEmbedding).card = (Late i t).card :=
    Finset.card_map _
  rw [← hmap]
  congr 1
  ext o
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hl, Finset.mem_map,
    Equiv.toEmbedding_apply, Late, onTime]
  constructor
  · intro ho
    exact ⟨o.1, by omega, (operation hu).right_inv o⟩
  · rintro ⟨j, hj, rfl⟩
    change i.2.getD j 0 < t j + 1
    omega

private lemma schedule_sound {i : Instance} {a t : Job i → ℕ}
    (h : Schedule i a t) :
    WellFormed i ∧ MultipurposeParallelTwoMachinesUnitChainsLateJobsFeasible i := by
  have hu (j : Job i) := (h.data.2 j).1
  have hd (o : Operation i.1.1) :=
    (h.data.2 o.1).2 _ (List.get_mem _ o.2)
  have hl (o : Operation i.1.1) : opLength i.1.1 o = 1 := (hd o).1
  have he (o : Operation i.1.1) : a o.1 ∈ eligible i.1.1 o := (hd o).2.1
  refine ⟨⟨⟨?_, ?_, ⟨h.bounds, fun j p => (Nat.lt_irrefl _) (no_cycle h.precedence p)⟩,
    h.chains⟩, h.dates⟩, ?_⟩
  · refine ⟨h.data.1, ?_, ?_, ?_⟩
    · intro l hm he
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
      have := hu ⟨j, hj⟩
      simp_all
    · intro l hm o ho he
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
      have := (h.data.2 ⟨j, hj⟩).2 o ho |>.2.1
      simp_all
    · intro l hm o ho m hmem
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
      have hp := (h.data.2 ⟨j, hj⟩).2 o ho |>.2.2 m hmem
      rw [h.data.1]
      omega
  · intro l hm
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
    exact ⟨hu ⟨j, hj⟩, fun o ho => ((h.data.2 ⟨j, hj⟩).2 o ho).1⟩
  · refine ⟨fun o => a o.1, fun o => t o.1, ⟨he, ?_, ?_⟩, ?_, ?_⟩
    · intro u v hne hm _ _
      have hj : u.1 ≠ v.1 := fun eq => hne ((operation hu).symm.injective eq)
      have hs := h.separate _ _ hj hm
      simp only [hl]
      change t u.1 + 1 ≤ t v.1 ∨ t v.1 + 1 ≤ t u.1
      omega
    · intro j k k' hk
      exfalso
      have hlt : k'.val < 1 := Nat.lt_of_lt_of_eq k'.isLt (hu j)
      omega
    · intro u v huv
      simp only [hl]
      exact Nat.succ_le_of_lt (h.precedence _ _ huv)
    · rw [late_card hu hl]
      exact h.budget

-- Replace a start time by its rank among the occupied slots.
private noncomputable def compress {ι : Type} [Fintype ι] (t : ι → ℕ) (j : ι) : ℕ :=
  ((Finset.univ.image t).filter fun n => n < t j).card

private lemma compress_lt {ι : Type} [Fintype ι] (t : ι → ℕ) {j k : ι}
    (h : t j < t k) : compress t j < compress t k := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2.trans h⟩
  · intro he
    have hj : t j ∈ (Finset.univ.image t).filter (· < t k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, h⟩
    rw [← he] at hj
    exact (Nat.lt_irrefl _) (Finset.mem_filter.mp hj).2

private lemma compress_le {ι : Type} [Fintype ι] (t : ι → ℕ) (j : ι) :
    compress t j ≤ t j := by
  have h : (Finset.univ.image t).filter (· < t j) ⊆ Finset.range (t j) := by
    intro n hn
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
  simpa [compress] using Finset.card_le_card h

private lemma compress_size {ι : Type} [Fintype ι] (t : ι → ℕ) (j : ι) :
    compress t j ≤ Fintype.card ι := by
  exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp))

private lemma schedule_complete {i : Instance} (hw : WellFormed i)
    (hf : MultipurposeParallelTwoMachinesUnitChainsLateJobsFeasible i) :
    ∃ a t : Job i → ℕ, Schedule i a t ∧ ∀ j, t j ≤ i.1.1.2.1.length := by
  classical
  obtain ⟨a, t, hs, hp, hl⟩ := hf
  have hu (j : Job i) := (hw.1.2.1 _ (List.get_mem _ j)).1
  let e := operation hu
  have hlen (o : Operation i.1.1) : opLength i.1.1 o = 1 :=
    (hw.1.2.1 _ (List.get_mem _ o.1)).2 _ (List.get_mem _ o.2)
  let t' : Job i → ℕ := t ∘ e
  refine ⟨a ∘ e, compress t', ⟨?_, hw.2, hw.1.2.2.1.1, ?_, ?_,
    hw.1.2.2.2, ?_⟩, ?_⟩
  · refine ⟨hw.1.1.1, fun j => ⟨hu j, ?_⟩⟩
    intro o ho
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ho
    have hk0 : k = 0 := by have := hu j; omega
    subst k
    refine ⟨hlen (e j), hs.1 (e j), fun m hm => ?_⟩
    have hb := hw.1.1.2.2.2 _ (List.get_mem _ j) _ (List.get_mem _ ⟨0, hk⟩) m hm
    rw [hw.1.1.1] at hb
    omega
  · intro j k hn hm
    have hd := hs.2.1 (e j) (e k) (fun eq => hn (e.injective eq)) hm
      (by rw [hlen]; decide) (by rw [hlen]; decide)
    rw [hlen, hlen] at hd
    rcases hd with hd | hd
    · exact (compress_lt t' (j := j) (k := k) (by change t (e j) < t (e k); omega)).ne
    · exact (compress_lt t' (j := k) (k := j) (by change t (e k) < t (e j); omega)).ne'
  · intro j k h
    have hd := hp (e j) (e k) h
    rw [hlen] at hd
    exact compress_lt t' (by change t (e j) < t (e k); omega)
  · have hsub : (Late i (compress t')).map e.toEmbedding ⊆
        (Finset.univ.filter fun o : Operation i.1.1 =>
          i.2.getD o.1 0 < t o + opLength i.1.1 o) := by
      intro o ho
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp ho
      have hn := (Finset.mem_filter.mp hj).2
      have hle := compress_le t' j
      simp only [onTime] at hn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlen]
      change i.2.getD j 0 < t (e j) + 1
      change compress t' j ≤ t (e j) at hle
      omega
    simpa only [Finset.card_map] using (Finset.card_le_card hsub).trans hl
  · intro j
    simpa using compress_size t' j

private lemma reachability {ι : Type} {t : ι → ℕ} {E R : ι → ι → Prop}
    (hlt : ∀ j k, R j k → t j < t k)
    (hR : ∀ j k, R j k ↔ ∃ c, E j c ∧ (k = c ∨ R c k)) (j k : ι) :
    R j k ↔ Relation.TransGen E j k := by
  have he (j k : ι) (h : E j k) : R j k := (hR j k).mpr ⟨k, h, Or.inl rfl⟩
  constructor
  · intro hj
    generalize hm : t k - t j = m
    induction m using Nat.strong_induction_on generalizing j with
    | ind m ih =>
      obtain ⟨c, hc, rfl | hck⟩ := (hR j k).mp hj
      · exact .single hc
      · have hjc := hlt _ _ (he _ _ hc)
        have hck' := hlt _ _ hck
        exact .head hc (ih (t k - t c) (by omega) c hck rfl)
  · intro h
    induction h using Relation.TransGen.head_induction_on with
    | single h => exact he _ _ h
    | head h _ ih => exact (hR _ _).mpr ⟨_, h, Or.inr ih⟩

private lemma covers_iff {i : Instance} {c : Certificate}
    (hr : ∀ (j : Job i) (k : ℕ), k ∈ reach c j ↔
      ∃ hk : k < i.1.1.2.1.length, Relation.TransGen (Prec i.1.2) j ⟨k, hk⟩) (j k : Job i) :
    covers c j k ↔ ImmediatePredecessor i.1.2 j k := by
  refine and_congr ((hr j k).trans ⟨fun h => h.2, fun h => ⟨k.isLt, h⟩⟩) ⟨?_, ?_⟩
  · exact fun h l hl => h ⟨l, (hr j l).mpr ⟨l.isLt, hl.1⟩, (hr l k).mpr ⟨k.isLt, hl.2⟩⟩
  · rintro h ⟨l, hjl, hlk⟩
    obtain ⟨hl, hjl⟩ := (hr j l).mp hjl
    exact h ⟨l, hl⟩ ⟨hjl, ((hr ⟨l, hl⟩ k).mp hlk).2⟩

private lemma late_card_le {i : Instance} {t r : Job i → ℕ}
    (hl : ∀ j, ¬ onTime i t j → r j < i.1.1.2.2)
    (hi : ∀ j k, j ≠ k → ¬ onTime i t j → ¬ onTime i t k → r j ≠ r k) :
    (Late i t).card ≤ i.1.1.2.2 := by
  have he : Function.Injective (fun j : ↥(Late i t) =>
      (⟨r j, hl j (Finset.mem_filter.mp j.property).2⟩ : Fin i.1.1.2.2)) := by
    intro j k h
    apply Subtype.ext
    by_contra hn
    exact hi j k hn (Finset.mem_filter.mp j.property).2 (Finset.mem_filter.mp k.property).2
      (congrArg Fin.val h)
  simpa using Fintype.card_le_of_injective _ he

private lemma check_sound {i : Instance} {c : Certificate} (h : check i c) :
    WellFormed i ∧ MultipurposeParallelTwoMachinesUnitChainsLateJobsFeasible i := by
  obtain ⟨⟨hm, hd⟩, hb, -, h⟩ := h
  have hjob (j : Job i) := (h j j.isLt).1
  have hpair (j k : Job i) (hn : j ≠ k) :=
    ((h j j.isLt).2.2 k k.isLt).1 fun he => hn (Fin.ext he)
  have hchain (j k l : Job i) := ((h j j.isLt).2.2 k k.isLt).2.2 l l.isLt
  have hreach := reachability (t := fun j : Job i => (row c j).2.1) (E := Prec i.1.2)
    (R := fun j k => k.val ∈ reach c j) (fun j k hk => ((hjob j).2.2 k hk).2.1) fun j k => by
      constructor
      · intro hk
        obtain ⟨-, -, ⟨p, q⟩, he, rfl, hq⟩ := (hjob j).2.2 k hk
        exact ⟨⟨q, (hb _ he).1.2⟩, he, hq.imp Fin.ext id⟩
      · rintro ⟨l, he, rfl | hk⟩
        · exact (hb _ he).2.1
        · exact (hb _ he).2.2 k hk
  have hcov := covers_iff (i := i) (c := c) fun j k =>
    ⟨fun hk => ⟨((hjob j).2.2 k hk).1, (hreach j ⟨k, _⟩).mp hk⟩, fun ⟨_, hk⟩ => (hreach j _).mpr hk⟩
  refine schedule_sound (a := fun j => (row c j).1) (t := fun j => (row c j).2.1)
    ⟨⟨hm, fun j => ?_⟩, hd, fun e he => (hb e he).1, fun j k hn => (hpair j k hn).1,
      fun j k he => ((hjob j).2.2 k (hb _ he).2.1).2.1, ⟨fun j k l h₁ h₂ => ?_,
      fun j k l h₁ h₂ => ?_⟩, late_card_le (fun j => (hjob j).2.1) fun j k hn => (hpair j k hn).2⟩
  · simpa using (hjob j).1
  · exact Fin.ext (hchain j k l (Or.inl ⟨(hcov j k).mpr h₁, (hcov j l).mpr h₂⟩))
  · exact Fin.ext (hchain j k l (Or.inr ⟨(hcov k j).mpr h₁, (hcov l j).mpr h₂⟩))

-- Encoded length of a certificate for at most `n` jobs, whose numbers are all at most `n + 2`.
private def certSize {R : Type} [Semiring R] (n : R) : R :=
  pairSize (listSize (n + 1) (n + 2)) (listSize n (pairSize (n + 2) (pairSize (n + 2)
    (pairSize (n + 2) (listSize n (n + 2))))))

private lemma check_complete {i : Instance} (hw : WellFormed i)
    (hf : MultipurposeParallelTwoMachinesUnitChainsLateJobsFeasible i) {N : ℕ}
    (hN : i.1.1.2.1.length ≤ N) :
    ∃ c : Certificate, check i c ∧ (bitEncode c).length ≤ certSize N := by
  classical
  obtain ⟨a, t, h, ht⟩ := schedule_complete hw hf
  let n := i.1.1.2.1.length
  let e := (Late i t).equivFin
  let rank (j : Job i) : ℕ := if hj : j ∈ Late i t then (e ⟨j, hj⟩).val else 0
  let reachable (j : Job i) := (List.range n).filter fun k =>
    ∃ hk : k < n, Relation.TransGen (Prec i.1.2) j ⟨k, hk⟩
  let u (j : Job i) : Row := (a j, t j, rank j, reachable j)
  let c : Certificate := (List.range (n + 1), List.ofFn u)
  have hu (j : ℕ) (hj : j < n) : row c j = u ⟨j, hj⟩ := by
    simp only [row, c]
    rw [List.getD_eq_getElem _ _ (by rwa [List.length_ofFn]), List.getElem_ofFn]
  have hD : ∀ k ≤ n, k ∈ c.1 := fun k hk => List.mem_range.mpr (Nat.lt_succ_of_le hk)
  have hr (j : Job i) (k : ℕ) : k ∈ reach c j ↔
      ∃ hk : k < n, Relation.TransGen (Prec i.1.2) j ⟨k, hk⟩ := by
    simp only [reach, hu j j.isLt, u, reachable, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have hcov := covers_iff hr
  have rank_lt (j : Job i) (hj : j ∈ Late i t) : rank j < (Late i t).card := by
    simp [rank, hj]
  refine ⟨c, ⟨⟨h.data.1, h.dates⟩, ?_, hD, fun j hj => ⟨⟨?_, ?_, ?_⟩, hD, fun k hk =>
    ⟨?_, hD, fun l hl => ?_⟩⟩⟩, ?_⟩
  · rintro ⟨p, q⟩ he
    obtain ⟨hp, hq⟩ := h.bounds _ he
    have he : Prec i.1.2 (⟨p, hp⟩ : Job i) ⟨q, hq⟩ := he
    refine ⟨⟨hp, hq⟩, (hr ⟨p, hp⟩ q).mpr ⟨hq, .single he⟩, fun k hk => ?_⟩
    obtain ⟨hk, hqk⟩ := (hr ⟨q, hq⟩ k).mp hk
    exact (hr ⟨p, hp⟩ k).mpr ⟨hk, .head he hqk⟩
  · rw [hu j hj, List.getD_eq_getElem _ _ hj]
    exact h.data.2 ⟨j, hj⟩
  · rw [tardy, hu j hj]
    exact fun hl => (rank_lt ⟨j, hj⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)).trans_le
      h.budget
  · intro k hk
    obtain ⟨hk, hjk⟩ := (hr ⟨j, hj⟩ k).mp hk
    rw [hu j hj, hu k hk]
    refine ⟨hk, no_cycle h.precedence hjk, ?_⟩
    obtain ⟨l, hl, hlk⟩ := Relation.TransGen.head'_iff.mp hjk
    refine ⟨(j, l.val), hl, rfl, ?_⟩
    obtain he | hlk := Relation.reflTransGen_iff_eq_or_transGen.mp hlk
    · exact Or.inl (congrArg Fin.val he)
    · exact Or.inr ((hr l k).mpr ⟨hk, hlk⟩)
  · intro hjk
    rw [tardy, tardy, hu j hj, hu k hk]
    refine ⟨h.separate ⟨j, hj⟩ ⟨k, hk⟩ fun he => hjk (congrArg Fin.val he), fun h₁ h₂ he => hjk ?_⟩
    have hj' : ⟨j, hj⟩ ∈ Late i t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁⟩
    have hk' : ⟨k, hk⟩ ∈ Late i t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₂⟩
    simp only [u, rank, dite_eq_left hj', dite_eq_left hk'] at he
    exact congrArg (fun z : ↥(Late i t) => z.val.val) (e.injective (Fin.ext he))
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact congrArg Fin.val (h.chains.1 ⟨j, hj⟩ ⟨k, hk⟩ ⟨l, hl⟩ ((hcov _ _).mp h₁)
        ((hcov _ _).mp h₂))
    · exact congrArg Fin.val (h.chains.2 ⟨j, hj⟩ ⟨k, hk⟩ ⟨l, hl⟩ ((hcov _ _).mp h₁)
        ((hcov _ _).mp h₂))
  · have hs {b : ℕ} (hb : b ≤ N + 2) : (bitEncode b).length ≤ N + 2 := by
      rw [BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans hb
    refine pair_bound (list_bound (by simpa [c] using hN) fun k hk => hs ?_)
      (list_bound (by simpa [c] using hN) fun y hy => ?_)
    · have := List.mem_range.mp hk
      omega
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
      have hm : a j ≤ 2 := by
        have hl := (h.data.2 j).1
        have hp := (h.data.2 j).2 _ (List.getElem_mem (n := 0) (by omega))
        have := hp.2.2 _ hp.2.1
        omega
      have hc : (Late i t).card ≤ n := by simpa using Finset.card_le_univ (Late i t)
      have hq : rank j ≤ n := by
        by_cases hj : j ∈ Late i t
        · exact (rank_lt j hj).le.trans hc
        · simp [rank, hj]
      have := ht j
      refine pair_bound (hs (by omega)) (pair_bound (hs (by omega)) (pair_bound (hs (by omega))
        (list_bound ?_ fun k hk => hs ?_)))
      · exact (List.length_filter_le _ _).trans (by simpa using hN)
      · have := List.mem_range.mp (List.mem_filter.mp hk).1
        omega

private lemma job_count {x : Bits} {i : Instance} (h : bitDecode x = some i) :
    i.1.1.2.1.length ≤ x.length := by
  obtain ⟨p, r, hx, hp, _⟩ := decoded_pair_parts h
  obtain ⟨s, a, hp', hs, _⟩ := decoded_pair_parts hp
  apply (decoded_middle_list_length_le hs).trans
  simp only [hx, hp', List.length_append, length_delimit]
  omega

private lemma membership :
    multipurposeParallelTwoMachinesUnitChainsLateJobsDec ∈ Cslib.Complexity.NP := by
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  obtain ⟨V, hV, hv⟩ := Test.verifier (R := check) testCheck
    (polyDecodable_prod (polyDecodable_prod (polyDecodable_prod hn (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list (polyDecodable_prod hn hl))) hn))
        (polyDecodable_list (polyDecodable_prod hn hn))) hl)
    (polyDecodable_prod hl (polyDecodable_list
      (polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_prod hn hl)))))
  refine ⟨certSize Polynomial.X, V, hV, fun x => ?_⟩
  simp only [hv]
  cases hx : bitDecode (α := Instance) x with
  | none => simp [multipurposeParallelTwoMachinesUnitChainsLateJobsDec, hx]
  | some i =>
    simp only [multipurposeParallelTwoMachinesUnitChainsLateJobsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hl⟩ := check_complete hw hf (job_count hx)
      exact ⟨bitEncode c, by simpa [certSize, pairSize, listSize] using hl, i, c, rfl,
        bitDecode_bitEncode c, hc⟩
    · rintro ⟨_, _, _, _, ⟨⟩, _, hc⟩
      exact check_sound hc

end Helpers

/-- **MPM PARALLEL MACHINES `PMPM2|chains; pᵢ = 1|ΣUᵢ` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem multipurposeParallelTwoMachinesUnitChainsLateJobs_mem_NP :
    multipurposeParallelTwoMachinesUnitChainsLateJobsDec ∈ Cslib.Complexity.NP := by
  exact membership

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsLateJobs
