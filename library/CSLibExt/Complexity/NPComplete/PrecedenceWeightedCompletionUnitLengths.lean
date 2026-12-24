/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PrecedenceWeightedCompletionUnitLengthsDefs
import CSLibExt.Complexity.NPComplete.MaxDirectedCutHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# SAT reduces to precedence scheduling with unit lengths

The theorem `satDec_polyManyOneRed_precedenceWeightedCompletionUnitLengths` constructs a
polynomial-time reduction preserving acceptance on every bit string.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceWeightedCompletionUnitLengths

open Finset PrecedenceWeightedCompletion

section Helpers

private theorem rankOrder {n : ℕ} (f : Fin n → ℕ) (hf : Function.Injective f) :
    ∃ r : Fin n ≃ Fin n, ∀ u v, r u < r v ↔ f u < f v := by
  let S := univ.image f
  have hS : S.card = n := (card_image_of_injective _ hf).trans (by simp)
  let r (u : Fin n) : Fin n :=
    (S.orderIsoOfFin hS).symm ⟨f u, mem_image_of_mem f (mem_univ u)⟩
  have hr (u v : Fin n) : r u < r v ↔ f u < f v := (S.orderIsoOfFin hS).symm.lt_iff_lt
  have hi : Function.Injective r := by
    intro u v h
    apply hf
    exact le_antisymm (not_lt.mp fun hv => ((hr v u).mpr hv).ne h.symm)
      (not_lt.mp fun hu => ((hr u v).mpr hu).ne h)
  exact ⟨Equiv.ofBijective r ⟨hi, Finite.surjective_of_injective hi⟩, hr⟩

private theorem rank_le {n : ℕ} {f : Fin n → ℕ} (hf : Function.Injective f)
    (r : Fin n ≃ Fin n) (hr : ∀ u v, r u < r v ↔ f u < f v) (u : Fin n) :
    (r u).val ≤ f u := by
  let z := r u
  let g (j : Fin z.val) : Fin (f u) :=
    ⟨f (r.symm ⟨j, j.isLt.trans z.isLt⟩), (hr _ _).mp (by
      rw [Equiv.apply_symm_apply]; exact j.isLt)⟩
  have hi : Function.Injective g := by
    intro i j h
    have he := r.symm.injective (hf (congrArg Fin.val h))
    exact Fin.ext (congrArg (Fin.val (n := n)) he)
  simpa using Fintype.card_le_of_injective g hi

private def rankCost {n : ℕ} (arc : Fin n → Fin n → Bool) (r : Fin n ≃ Fin n) : ℕ :=
  ∑ p : Fin n × Fin n, if arc p.1 p.2 then (r p.1).val + 1
    else max (r p.1).val (r p.2).val + 1

private def distance {n : ℕ} (arc : Fin n → Fin n → Bool) (r : Fin n ≃ Fin n) : ℕ :=
  ∑ p : Fin n × Fin n, if arc p.1 p.2 then (r p.2).val - (r p.1).val else 0

private def fullCost (n : ℕ) : ℕ :=
  ∑ p : Fin n × Fin n, (max p.1.val p.2.val + 1)

private theorem rankCost_add_distance {n : ℕ} (arc : Fin n → Fin n → Bool)
    (r : Fin n ≃ Fin n) : rankCost arc r + distance arc r = fullCost n := by
  unfold rankCost distance
  rw [← sum_add_distrib]
  calc
    _ = ∑ p : Fin n × Fin n, (max (r p.1).val (r p.2).val + 1) := by
      apply sum_congr rfl
      intro p _
      split <;> omega
    _ = fullCost n := (Equiv.prodCongr r r).sum_comp (fun p => max p.1.val p.2.val + 1)

private abbrev Job (n m : ℕ) := (Fin n × Fin (m + 1)) ⊕ (Fin n × Fin n)

private def jobIndex (n m : ℕ) : Job n m ≃ Fin (n * (m + 1) + n * n) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv

private def endJob {n m : ℕ} (v : Fin n) : Job n m := .inl (v, Fin.last m)

private def Precedes {n m : ℕ} (arc : Fin n → Fin n → Bool) : Job n m → Job n m → Prop
  | .inl (u, j), .inl (v, k) => u = v ∧ j < Fin.last m ∧ k = Fin.last m
  | .inl (u, j), .inr (v, w) => j = Fin.last m ∧ (u = v ∨ u = w ∧ arc v w = false)
  | .inr _, _ => False

private def unitJob {n m : ℕ} : Job n m → ℕ × ℕ
  | .inl _ => (1, 1)
  | .inr _ => (1, 2)

private def overhead (n : ℕ) := n * n * (n * (n * n))
private def padding (n : ℕ) := overhead n + 1

private def unitCost (t : ℕ) : ℕ := ∑ a : Fin t, (a.val + 1)

private def jobList (n m : ℕ) : List (ℕ × ℕ) :=
  List.ofFn fun i => unitJob ((jobIndex n m).symm i)

private def edgeList {n m : ℕ} (arc : Fin n → Fin n → Bool) : List (ℕ × ℕ) :=
  (List.finRange n).flatMap fun u =>
    ((List.finRange m).map fun j =>
      ((jobIndex n m (.inl (u, j.castSucc))).val, (jobIndex n m (endJob u)).val)) ++
    (List.finRange n).flatMap fun v =>
      ((jobIndex n m (endJob u)).val, (jobIndex n m (.inr (u, v))).val) ::
      if arc u v then [] else
        [((jobIndex n m (endJob v)).val, (jobIndex n m (.inr (u, v))).val)]

private theorem mem_edgeList {n m : ℕ} {arc : Fin n → Fin n → Bool} {a b : Job n m}
    (h : Precedes arc a b) :
    ((jobIndex n m a).val, (jobIndex n m b).val) ∈ edgeList (m := m) arc := by
  cases a with
  | inr a => exact False.elim (by cases b <;> exact h)
  | inl a =>
    obtain ⟨u, j⟩ := a
    cases b with
    | inl b =>
      obtain ⟨v, k⟩ := b
      obtain ⟨rfl, hj, rfl⟩ := h
      refine List.mem_flatMap.mpr ⟨u, by simp, List.mem_append_left _ ?_⟩
      let l : Fin m := ⟨j.val, hj⟩
      have he : l.castSucc = j := Fin.ext rfl
      exact List.mem_map.mpr ⟨l, by simp, by rw [he]; rfl⟩
    | inr p =>
      obtain ⟨v, w⟩ := p
      obtain ⟨rfl, rfl | ⟨rfl, ha⟩⟩ := h
      · exact List.mem_flatMap.mpr ⟨u, by simp, List.mem_append_right _
          (List.mem_flatMap.mpr ⟨w, by simp, List.mem_cons_self⟩)⟩
      · exact List.mem_flatMap.mpr ⟨v, by simp, List.mem_append_right _
          (List.mem_flatMap.mpr ⟨u, by simp, by simp [ha, endJob]⟩)⟩

private theorem edgeList_valid {n m : ℕ} {arc : Fin n → Fin n → Bool} {e : ℕ × ℕ}
    (he : e ∈ edgeList (m := m) arc) :
    ∃ a b : Job n m, e = ((jobIndex n m a).val, (jobIndex n m b).val) ∧
      Precedes arc a b := by
  simp only [edgeList, List.mem_flatMap, List.mem_append, List.mem_map, List.mem_cons] at he
  obtain ⟨u, _, h⟩ := he
  rcases h with ⟨j, _, rfl⟩ | ⟨v, _, h | h⟩
  · exact ⟨_, _, rfl, ⟨rfl, j.isLt, rfl⟩⟩
  · subst e
    exact ⟨_, _, rfl, ⟨rfl, Or.inl rfl⟩⟩
  · split at h
    · simp at h
    · rename_i ha
      simp only [List.mem_singleton] at h
      subst e
      exact ⟨_, _, rfl, ⟨rfl, Or.inr ⟨rfl, Bool.eq_false_iff.mpr ha⟩⟩⟩

private def target {n : ℕ} (arc : Fin n → Fin n → Bool) (bound : ℕ) :
    PrecedenceWeightedCompletionInstance :=
  let m := overhead n
  (jobList n m, edgeList (m := m) arc,
    unitCost (n * (m + 1) + n * n) + padding n * bound + m)

private theorem target_wellFormed {n : ℕ} (arc : Fin n → Fin n → Bool) (b : ℕ)
    (hn : 0 < n) : RestrictedWellFormed (target arc b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    obtain ⟨a, b, rfl, hab⟩ := edgeList_valid he
    have hne : a ≠ b := by
      rintro rfl
      cases a with
      | inr _ => exact hab
      | inl x =>
        obtain ⟨_, hlt, heq⟩ := hab
        exact hlt.ne heq
    refine ⟨by simp [target, jobList],
      by simp [target, jobList], ?_⟩
    intro h
    exact hne ((jobIndex n (overhead n)).injective (Fin.ext h))
  · intro j hj
    simp only [target, jobList, List.mem_ofFn] at hj
    obtain ⟨i, rfl⟩ := hj
    cases (jobIndex n (overhead n)).symm i <;> simp [unitJob]
  · have h := Nat.mul_pos (Nat.mul_pos hn hn) (Nat.mul_pos hn (Nat.mul_pos hn hn))
    simp only [target, overhead]
    omega

private theorem fold_units {t : ℕ} (jobs : List (ℕ × ℕ))
    (f : Fin t → ℕ) (h : ∀ i, (jobs.getD (f i) (0, 0)).1 = 1) (x y : ℕ) :
    ((List.ofFn f).foldl (WeightedCompletionStep jobs) (x, y)).2 =
      y + ∑ i, (jobs.getD (f i) (0, 0)).2 * (x + i.val + 1) := by
  induction t generalizing x y with
  | zero => simp
  | succ t ih =>
    rw [List.ofFn_succ, List.foldl_cons, WeightedCompletionStep, h, ih,
      Fin.sum_univ_succ]
    · simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ]
      rw [Nat.add_assoc]
      simp only [Nat.add_assoc, Nat.add_left_comm 1]
    · exact fun i => h i.succ

private def jobOrder {t : ℕ} (r : Fin t ≃ Fin t) : List ℕ :=
  List.ofFn fun i => (r.symm i).val

private theorem jobOrder_perm {t : ℕ} (r : Fin t ≃ Fin t) :
    (jobOrder r).Perm (List.range t) := by
  have hd : (jobOrder r).Nodup :=
    List.nodup_ofFn.mpr (Fin.val_injective.comp r.symm.injective)
  have hs : jobOrder r ⊆ List.range t := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact List.mem_range.mpr (r.symm i).isLt
  exact (hd.subperm hs).perm_of_length_le (by simp [jobOrder])

private theorem idxOf_jobOrder {t : ℕ} (r : Fin t ≃ Fin t) (i : Fin t) :
    (jobOrder r).idxOf i.val = (r i).val := by
  have hn := (jobOrder_perm r).nodup_iff.mpr List.nodup_range
  have hi : (r i).val < (jobOrder r).length := by simp [jobOrder]
  have he : (jobOrder r)[(r i).val] = i.val := by simp [jobOrder]
  rw [← he, hn.idxOf_getElem _ hi]

private theorem eq_jobOrder {t : ℕ} {ord : List ℕ} (hp : ord.Perm (List.range t)) :
    ∃ r : Fin t ≃ Fin t, jobOrder r = ord := by
  have ht : ord.length = t := hp.length_eq.trans List.length_range
  have hn := hp.nodup_iff.mpr List.nodup_range
  let f (i : Fin t) : Fin t :=
    ⟨ord[i.val]'(ht.symm ▸ i.isLt), List.mem_range.mp
      (hp.mem_iff.mp (List.getElem_mem (ht.symm ▸ i.isLt)))⟩
  have hf : Function.Injective f := by
    intro i j h
    have e := congrArg (fun z : Fin t => ord.idxOf z.val) h
    dsimp [f] at e
    rwa [hn.idxOf_getElem, hn.idxOf_getElem, ← Fin.ext_iff] at e
  let r := Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩
  refine ⟨r.symm, List.ext_getElem (by simp [jobOrder, ht]) fun i h₁ h₂ => ?_⟩
  simp only [jobOrder, Equiv.symm_symm, List.getElem_ofFn]
  rfl

private theorem unitJobs_get {n m : ℕ} (x : Job n m) :
    (jobList n m).getD (jobIndex n m x).val (0, 0) = unitJob x := by
  rw [List.getD_eq_getElem _ _ (by simp [jobList])]
  simp [jobList]

private theorem jobOrder_cost {n m : ℕ} (r : Fin (n * (m + 1) + n * n) ≃
    Fin (n * (m + 1) + n * n)) :
    WeightedCompletion (jobList n m) (jobOrder r) =
      unitCost (n * (m + 1) + n * n) +
        ∑ p : Fin n × Fin n, ((r (jobIndex n m (.inr p))).val + 1) := by
  have hj (j) : (jobList n m).getD j.val (0, 0) = unitJob ((jobIndex n m).symm j) := by
    simpa only [Equiv.apply_symm_apply] using unitJobs_get ((jobIndex n m).symm j)
  unfold WeightedCompletion jobOrder
  rw [fold_units]
  · simp only [Nat.zero_add, hj]
    rw [← ((jobIndex n m).trans r).sum_comp]
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    let time (j : Job n m) := (r (jobIndex n m j)).val + 1
    have hu : unitCost (n * (m + 1) + n * n) = ∑ j, time j :=
      (((jobIndex n m).trans r).sum_comp (fun i => i.val + 1)).symm
    change (∑ j : Job n m, (unitJob j).2 * time j) =
      unitCost (n * (m + 1) + n * n) + ∑ p : Fin n × Fin n, time (.inr p)
    rw [hu, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [unitJob, one_mul, two_mul, sum_add_distrib]
    omega
  · intro i
    rw [hj]
    cases (jobIndex n m).symm (r.symm i) <;> rfl

private theorem minimizePairs {n : ℕ} {arc : Fin n → Fin n → Bool} {b : ℕ} :
    PrecedenceWeightedCompletionFeasible (target arc b) ↔
      ∃ r : Fin (n * (overhead n + 1) + n * n) ≃
        Fin (n * (overhead n + 1) + n * n),
        (∀ a c, Precedes arc a c →
          r (jobIndex n (overhead n) a) < r (jobIndex n (overhead n) c)) ∧
        (∑ p : Fin n × Fin n, ((r (jobIndex n (overhead n) (.inr p))).val + 1)) ≤
          padding n * b + overhead n := by
  have ht : (target arc b).1.length = n * (overhead n + 1) + n * n := by
    simp [target, jobList]
  constructor
  · rintro ⟨ord, ho, hprec, hcost⟩
    rw [ht] at ho
    obtain ⟨r, rfl⟩ := eq_jobOrder ho
    refine ⟨r, fun a c hac => ?_, ?_⟩
    · have h := hprec _ (mem_edgeList hac)
      exact (show (r (jobIndex n (overhead n) a)).val < (r (jobIndex n (overhead n) c)).val by
        simpa only [idxOf_jobOrder] using h)
    · change WeightedCompletion (jobList n (overhead n)) (jobOrder r) ≤ _ at hcost
      rw [jobOrder_cost] at hcost
      simp only [target] at hcost
      omega
  · rintro ⟨r, hr, hc⟩
    refine ⟨jobOrder r, ht.symm ▸ jobOrder_perm r, ?_, ?_⟩
    · intro p hp
      have he : p ∈ edgeList (m := overhead n) arc := hp
      obtain ⟨a, c, rfl, h⟩ := edgeList_valid he
      rw [idxOf_jobOrder, idxOf_jobOrder]
      exact hr a c h
    · change WeightedCompletion (jobList n (overhead n)) (jobOrder r) ≤ _
      rw [jobOrder_cost]
      simp only [target]
      omega

private def release {n : ℕ} (arc : Fin n → Fin n → Bool) (r : Fin n ≃ Fin n)
    (p : Fin n × Fin n) : Fin n :=
  if arc p.1 p.2 then r p.1 else max (r p.1) (r p.2)

private theorem rankCost_release {n : ℕ} (arc : Fin n → Fin n → Bool) (r : Fin n ≃ Fin n) :
    rankCost arc r = ∑ p, ((release arc r p).val + 1) := by
  unfold rankCost
  apply sum_congr rfl
  intro p _
  unfold release
  split <;> rfl

private theorem blockBound {n m : ℕ} {arc : Fin n → Fin n → Bool}
    (f : Job n m → ℕ) (hf : Function.Injective f)
    (hp : ∀ a b, Precedes arc a b → f a < f b)
    (r : Fin n ≃ Fin n)
    (hr : ∀ u v, r u < r v ↔ f (endJob u) < f (endJob v)) (v : Fin n) :
    ((r v).val + 1) * (m + 1) ≤ f (endJob v) + 1 := by
  let embed (a : Fin ((r v).val + 1)) : Fin n :=
    r.symm ⟨a.val, a.isLt.trans_le (Nat.succ_le_of_lt (r v).isLt)⟩
  have hEmbed : Function.Injective embed := by
    intro i j h
    exact Fin.ext (congrArg (Fin.val (n := n)) (r.symm.injective h))
  have before (a : Fin ((r v).val + 1)) : f (endJob (embed a)) ≤ f (endJob v) := by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ a.isLt) with ha | ha
    · apply ((hr _ _).mp ?_).le
      rw [show r (embed a) = ⟨a.val, a.isLt.trans_le (Nat.succ_le_of_lt (r v).isLt)⟩ from
        r.apply_symm_apply _]
      exact ha
    · have h : embed a = v := by
        apply r.injective
        simp only [embed, Equiv.apply_symm_apply]
        exact Fin.ext ha
      rw [h]
  let g (a : Fin ((r v).val + 1) × Fin (m + 1)) : Fin (f (endJob v) + 1) :=
    ⟨f (.inl (embed a.1, a.2)), Nat.lt_succ_of_le (by
      apply le_trans _ (before a.1)
      rcases lt_or_eq_of_le (Fin.le_last a.2) with h | h
      · exact (hp (.inl (embed a.1, a.2)) (endJob (embed a.1)) ⟨rfl, h, rfl⟩).le
      · rw [h, endJob])⟩
  have hg : Function.Injective g := by
    intro a b h
    have h' := Prod.mk.inj (Sum.inl.inj (hf (congrArg Fin.val h)))
    exact Prod.ext (hEmbed h'.1) h'.2
  simpa using Fintype.card_le_of_injective g hg

private def packTime {n m : ℕ} (arc : Fin n → Fin n → Bool) (r : Fin n ≃ Fin n) :
    Job n m → Fin n × Fin ((m + 1) + n * n)
  | .inl (v, j) => (r v, j.castAdd (n * n))
  | .inr p => (release arc r p, (finProdFinEquiv p).natAdd (m + 1))

private theorem packTime_injective {n m : ℕ} (arc : Fin n → Fin n → Bool)
    (r : Fin n ≃ Fin n) : Function.Injective (packTime (m := m) arc r) := by
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      refine congrArg Sum.inl (Prod.ext (r.injective (congrArg Prod.fst h)) (Fin.ext ?_))
      exact congrArg (fun z => z.2.val) h
    | inr b =>
      have he := congrArg (fun z => z.2.val) h
      change a.2.val = m + 1 + (finProdFinEquiv b).val at he
      have := a.2.isLt
      omega
  | inr a =>
    cases b with
    | inl b =>
      have he := congrArg (fun z => z.2.val) h
      change m + 1 + (finProdFinEquiv a).val = b.2.val at he
      have := b.2.isLt
      omega
    | inr b =>
      refine congrArg Sum.inr (finProdFinEquiv.injective (Fin.ext ?_))
      have he := congrArg (fun z => z.2.val) h
      exact Nat.add_left_cancel he

private def clock {n m : ℕ} (arc : Fin n → Fin n → Bool) (r : Fin n ≃ Fin n)
    (j : Job n m) : ℕ := (finProdFinEquiv (packTime arc r j)).val

private theorem clock_precedes {n m : ℕ} {arc : Fin n → Fin n → Bool}
    (r : Fin n ≃ Fin n) {a b : Job n m} (h : Precedes arc a b) :
    clock arc r a < clock arc r b := by
  cases a with
  | inr u => cases b <;> exact h.elim
  | inl a =>
    obtain ⟨u, j⟩ := a
    cases b with
    | inl b =>
      obtain ⟨v, k⟩ := b
      obtain ⟨rfl, hj, rfl⟩ := h
      exact Nat.add_lt_add_right (show j.val < m from hj) _
    | inr p =>
      obtain ⟨v, w⟩ := p
      obtain ⟨rfl, hu⟩ := h
      have hrel : (r u).val ≤ (release arc r (v, w)).val := by
        rcases hu with rfl | ⟨rfl, he⟩
        · simp only [release]
          split
          · exact le_rfl
          · exact le_max_left _ _
        · simp only [release, he, Bool.false_eq_true, ↓reduceIte]
          exact le_max_right _ _
      have hm := Nat.mul_le_mul_left ((m + 1) + n * n) hrel
      change m + ((m + 1) + n * n) * (r u).val <
        m + 1 + (finProdFinEquiv (v, w)).val +
          ((m + 1) + n * n) * (release arc r (v, w)).val
      omega

private theorem target_feasible {n : ℕ} (arc : Fin n → Fin n → Bool) (b : ℕ) :
    PrecedenceWeightedCompletionFeasible (target arc b) ↔
      ∃ r : Fin n ≃ Fin n, rankCost arc r ≤ b := by
  rw [minimizePairs]
  let m := overhead n
  let ix := jobIndex n m
  let T := n * (m + 1) + n * n
  constructor
  · rintro ⟨q, hq, hcost⟩
    let f (a : Job n m) := (q (ix a)).val
    have hf : Function.Injective f := Fin.val_injective.comp (q.injective.comp ix.injective)
    have hp (a c) (h : Precedes arc a c) : f a < f c := hq a c h
    obtain ⟨r, hr⟩ := rankOrder (fun v => f (endJob v))
      (fun _ _ h => (Prod.mk.inj (Sum.inl.inj (hf h))).1)
    refine ⟨r, ?_⟩
    have H (p : Fin n × Fin n) : (m + 1) * ((release arc r p).val + 1) ≤
        f (.inr p) + 1 := by
      have first := blockBound f hf hp r hr p.1
      have precedesFirst : f (endJob p.1) < f (.inr p) := hp _ _ ⟨rfl, Or.inl rfl⟩
      by_cases h : arc p.1 p.2 = true
      · rw [release, ite_eq_left h, Nat.mul_comm]
        exact first.trans (Nat.add_le_add_right precedesFirst.le 1)
      · have precedesSecond : f (endJob p.2) < f (.inr p) :=
          hp _ _ ⟨rfl, Or.inr ⟨rfl, Bool.eq_false_iff.mpr h⟩⟩
        have second := blockBound f hf hp r hr p.2
        rw [release, ite_eq_right h]
        rcases le_total (r p.1) (r p.2) with h | h
        · rw [max_eq_right h, Nat.mul_comm]
          exact second.trans (Nat.add_le_add_right precedesSecond.le 1)
        · rw [max_eq_left h, Nat.mul_comm]
          exact first.trans (Nat.add_le_add_right precedesFirst.le 1)
    have hh := sum_le_sum fun p (_ : p ∈ (univ : Finset (Fin n × Fin n))) => H p
    rw [← mul_sum, ← rankCost_release] at hh
    by_contra! hg
    have hl := Nat.mul_le_mul_left (m + 1) (Nat.succ_le_of_lt hg)
    rw [Nat.mul_succ] at hl
    change (∑ p : Fin n × Fin n, (f (.inr p) + 1)) ≤ (m + 1) * b + m at hcost
    omega
  · rintro ⟨r, h⟩
    let f : Fin T → ℕ := clock arc r ∘ ix.symm
    have hf : Function.Injective f := ((Fin.val_injective.comp finProdFinEquiv.injective).comp
      (packTime_injective arc r)).comp ix.symm.injective
    obtain ⟨q, hq⟩ := rankOrder f hf
    refine ⟨q, fun a c he => (hq _ _).mpr ?_, ?_⟩
    · change f (ix a) < f (ix c)
      simpa only [f, Function.comp_apply, Equiv.symm_apply_apply] using clock_precedes r he
    have H (p : Fin n × Fin n) : (q (ix (.inr p))).val + 1 ≤
        (m + 1) * ((release arc r p).val + 1) + (n * n) * n := by
      have hh := rank_le hf q hq (ix (.inr p))
      simp only [f, ix, Function.comp_apply, Equiv.symm_apply_apply] at hh
      have hs := (finProdFinEquiv p).isLt
      have hz := Nat.mul_le_mul_left (n * n) (Nat.succ_le_of_lt (release arc r p).isLt)
      change (q (ix (.inr p))).val ≤ m + 1 + (finProdFinEquiv p).val +
        ((m + 1) + n * n) * (release arc r p).val at hh
      rw [Nat.add_mul] at hh
      simp only [Nat.mul_succ] at hz ⊢
      omega
    have hh := sum_le_sum fun p (_ : p ∈ (univ : Finset (Fin n × Fin n))) => H p
    simp only [sum_add_distrib] at hh
    rw [← mul_sum, ← rankCost_release] at hh
    simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_id] at hh
    have hz := Nat.mul_le_mul_left (m + 1) h
    change (∑ p : Fin n × Fin n, ((q (ix (.inr p))).val + 1)) ≤ (m + 1) * b + m
    have he : n * n * (n * n * n) = m := by simp only [m, overhead, Nat.mul_assoc]
    rw [he] at hh
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_id]
    exact hh.trans (Nat.add_le_add_right hz m)

private def cutMass {n : ℕ} (arc : Fin n → Fin n → Bool) (S : Fin n → Prop)
    [DecidablePred S] : ℕ :=
  ∑ p : Fin n × Fin n, if arc p.1 p.2 = true ∧ S p.1 ∧ ¬ S p.2 then 1 else 0

private theorem cutMass_bound {n : ℕ} (arc : Fin n → Fin n → Bool) (S : Fin n → Prop)
    [DecidablePred S] : cutMass arc S ≤ n * n := by
  have h := sum_le_sum (s := (univ : Finset (Fin n × Fin n)))
    (f := fun p => if arc p.1 p.2 = true ∧ S p.1 ∧ ¬ S p.2 then 1 else 0)
    (g := fun _ => (1 : ℕ)) (fun i _ => by split <;> omega)
  simpa [cutMass] using h

private theorem cutMass_congr {n : ℕ} (arc : Fin n → Fin n → Bool)
    (S T : Fin n → Prop) [DecidablePred S] [DecidablePred T]
    (h : ∀ v, S v ↔ T v) : cutMass arc S = cutMass arc T := by
  unfold cutMass
  apply sum_congr rfl
  intro p _
  by_cases hS : arc p.1 p.2 = true ∧ S p.1 ∧ ¬ S p.2 <;> simp [← h, hS]

private theorem gap_count {n : ℕ} (a b : Fin n) :
    (∑ t : Fin n, if a < t ∧ t ≤ b then 1 else 0) = b.val - a.val := by
  rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  by_cases hab : a ≤ b
  · let A : Finset (Fin n) := univ.filter fun t => t.val < a.val + 1
    let B : Finset (Fin n) := univ.filter fun t => t.val < b.val + 1
    have hsub : A ⊆ B := by
      intro t
      simp only [A, B, mem_filter, mem_univ, true_and]
      exact fun h => h.trans_le (Nat.succ_le_succ hab)
    have hset : B \ A = univ.filter fun t => a < t ∧ t ≤ b := by
      ext t
      simp only [A, B, mem_sdiff, mem_filter, mem_univ, true_and, Fin.lt_def, Fin.le_def]
      omega
    rw [← hset, card_sdiff_of_subset hsub]
    simp only [A, B, Fin.card_filter_val_lt,
      min_eq_right (Nat.succ_le_of_lt a.isLt), min_eq_right (Nat.succ_le_of_lt b.isLt)]
    exact Nat.succ_sub_succ_eq_sub _ _
  · have hset : (univ.filter fun t => a < t ∧ t ≤ b) = ∅ := by
      refine filter_eq_empty_iff.mpr fun t _ h => hab (h.1.le.trans h.2)
    rw [hset, card_empty, Nat.sub_eq_zero_of_le (le_of_not_ge hab)]
    rfl

private theorem distance_eq_cuts {n : ℕ} (arc : Fin n → Fin n → Bool) (r : Fin n ≃ Fin n) :
    distance arc r = ∑ t : Fin n, cutMass arc (fun u => r u < r t) := by
  unfold cutMass distance
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  by_cases h : arc p.1 p.2 = true
  · simp only [h, true_and, ite_true, not_lt]
    rw [(r.sum_comp (fun t => if r p.1 < t ∧ t ≤ r p.2 then (1 : ℕ) else 0))]
    exact (gap_count (r p.1) (r p.2)).symm
  · simp [h]

private def enlargedArc {n l : ℕ} (arc : Fin n → Fin n → Bool) (a b : Fin (n + l)) : Bool :=
  if ha : a.val < n then
    if hb : b.val < n then arc ⟨a.val, ha⟩ ⟨b.val, hb⟩ else false
  else false

private theorem enlarged_cut {n l : ℕ} (arc : Fin n → Fin n → Bool) (S : Fin (n + l) → Prop)
    [DecidablePred S] :
    cutMass (enlargedArc arc) S = cutMass arc (fun u => S (u.castAdd l)) := by
  let term (u v : Fin (n + l)) :=
    if enlargedArc arc u v = true ∧ S u ∧ ¬ S v then (1 : ℕ) else 0
  let old (u v : Fin n) :=
    if arc u v = true ∧ S (u.castAdd l) ∧ ¬ S (v.castAdd l) then (1 : ℕ) else 0
  change (∑ p : Fin (n + l) × Fin (n + l), term p.1 p.2) =
    ∑ p : Fin n × Fin n, old p.1 p.2
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [← (finSumFinEquiv (m := n) (n := l)).sum_comp, Fintype.sum_sum_type]
  simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  have hzero (u : Fin l) (v : Fin (n + l)) : term (u.natAdd n) v = 0 := by
    simp [term, enlargedArc]
  simp only [hzero, sum_const_zero, add_zero]
  apply sum_congr rfl
  intro u _
  rw [← (finSumFinEquiv (m := n) (n := l)).sum_comp, Fintype.sum_sum_type]
  simp [term, old, enlargedArc, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, u.isLt]

private def gap (n : ℕ) := n * (n * n) + 1

private theorem largeDistance_iff_cut {n k : ℕ} (arc : Fin n → Fin n → Bool) :
    (∃ S : Finset (Fin n), k ≤ cutMass arc (fun u => u ∈ S)) ↔
      ∃ r : Fin (n + gap n) ≃ Fin (n + gap n),
        gap n * k ≤ distance (enlargedArc arc) r := by
  let l := gap n
  let N := n + l
  constructor
  · rintro ⟨S, hs⟩
    let level (u : Fin N) := if hu : u.val < n then
      if (⟨u.val, hu⟩ : Fin n) ∈ S then 0 else 2
      else 1
    let f (u : Fin N) := u.val + N * level u
    have hlevel {u v : Fin N} (h : level u < level v) : f u < f v := by
      have hm := Nat.mul_le_mul_left N (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at hm
      have := u.isLt
      dsimp [f]
      omega
    have hf : Function.Injective f := by
      intro u v h
      have he : level u = level v := le_antisymm
        (not_lt.mp fun g => (hlevel g).ne h.symm) (not_lt.mp fun g => (hlevel g).ne h)
      apply Fin.ext
      exact Nat.add_right_cancel (show u.val + N * level u = v.val + N * level u by
        simpa only [f, ← he] using h)
    obtain ⟨r, hr⟩ := rankOrder f hf
    refine ⟨r, ?_⟩
    rw [distance_eq_cuts, ← (finSumFinEquiv (m := n) (n := l)).sum_comp, Fintype.sum_sum_type]
    have hd (t : Fin l) : cutMass (enlargedArc arc) (fun u => r u < r (t.natAdd n)) =
        cutMass arc (fun u => u ∈ S) := by
      rw [enlarged_cut]
      apply cutMass_congr
      intro u
      have ht : level (t.natAdd n) = 1 := by simp [level]
      by_cases hu : u ∈ S
      · have hu' : level (u.castAdd l) = 0 := by simp [level, u.isLt, hu]
        exact iff_of_true ((hr _ _).mpr (hlevel (by omega))) hu
      · have hu' : level (u.castAdd l) = 2 := by simp [level, u.isLt, hu]
        exact iff_of_false (not_lt_of_gt ((hr _ _).mpr (hlevel (by omega)))) hu
    have hsum : l * k ≤ ∑ t : Fin l,
        cutMass (enlargedArc arc) (fun u => r u < r (finSumFinEquiv (.inr t))) := by
      calc
        _ = ∑ _ : Fin l, k := by simp
        _ ≤ _ := sum_le_sum fun t _ => by rwa [finSumFinEquiv_apply_right, hd]
    exact hsum.trans (Nat.le_add_left _ _)
  · rintro ⟨r, h⟩
    by_contra! hn
    rw [distance_eq_cuts, ← (finSumFinEquiv (m := n) (n := l)).sum_comp, Fintype.sum_sum_type] at h
    have hs (t : Fin N) : cutMass (enlargedArc arc) (fun u => r u < r t) < k := by
      let S := (univ : Finset (Fin n)).filter fun v => r (v.castAdd l) < r t
      rw [enlarged_cut (l := l), cutMass_congr arc _ (fun u => u ∈ S) (by simp [S])]
      exact hn S
    have hk : 0 < k := Nat.zero_lt_of_lt (hs (Fin.natAdd n ⟨0, Nat.succ_pos _⟩))
    have hL : (∑ u : Fin n, cutMass (enlargedArc arc)
        (fun v => r v < r (finSumFinEquiv (.inl u)))) ≤ n * (n * n) := by
      calc
        _ ≤ ∑ _ : Fin n, n * n := sum_le_sum fun _ _ => by
          rw [enlarged_cut]
          exact cutMass_bound _ _
        _ = _ := by simp
    have hR : (∑ u : Fin l, cutMass (enlargedArc arc)
        (fun v => r v < r (finSumFinEquiv (.inr u)))) ≤ l * (k - 1) := by
      calc
        _ ≤ ∑ _ : Fin l, (k - 1) := sum_le_sum fun u _ => by
          have := hs (finSumFinEquiv (.inr u))
          omega
        _ = _ := by simp
    have he : l * (k - 1) + l = l * k := by
      rw [← Nat.mul_succ, show (k - 1).succ = k by omega]
    change l * k ≤ _ at h
    have hl : n * (n * n) + 1 = l := rfl
    omega

open MaxDirectedCut (MaxDirectedCutInstance maxDirectedCutDec)

private def endpointLabels (es : List (ℕ × ℕ)) : List ℕ :=
  es.flatMap fun p => [p.1, p.2]

private theorem endpoints_mem {es : List (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ es) :
    p.1 ∈ endpointLabels es ∧ p.2 ∈ endpointLabels es := by
  exact ⟨List.mem_flatMap.mpr ⟨p, hp, by simp⟩, List.mem_flatMap.mpr ⟨p, hp, by simp⟩⟩

private def isFirst (labels : List ℕ) (u : Fin labels.length) : Prop :=
  labels.idxOf (labels.get u) = u.val

private def compressedArc (es : List (ℕ × ℕ))
    (u v : Fin (endpointLabels es).length) : Bool :=
  decide ((endpointLabels es).idxOf ((endpointLabels es).get u) = u.val ∧
    (endpointLabels es).idxOf ((endpointLabels es).get v) = v.val ∧
    ((endpointLabels es).get u, (endpointLabels es).get v) ∈ es)

private theorem compressed_cut_iff (i : MaxDirectedCutInstance)
    (hi : ∀ p ∈ i.2.1, p.1 < i.1 ∧ p.2 < i.1) :
    MaxDirectedCut.MaxDirectedCutFeasible i ↔
      ∃ S : Finset (Fin (endpointLabels i.2.1).length),
        i.2.2 ≤ cutMass (compressedArc i.2.1) (fun u => u ∈ S) := by
  classical
  let es := i.2.1
  let labels := endpointLabels es
  let V := Fin labels.length
  have labelBound (u : V) : labels.get u < i.1 := by
    have hu := List.get_mem labels u
    obtain ⟨p, hp, hu⟩ := List.mem_flatMap.mp hu
    rcases (show _ = _ ∨ _ = _ from by simpa only [List.mem_cons, List.not_mem_nil,
      or_false] using hu) with hu | hu
    · exact hu.symm ▸ (hi p hp).1
    · exact hu.symm ▸ (hi p hp).2
  let orig (u : V) : Fin i.1 := ⟨labels.get u, labelBound u⟩
  let canon (u : ℕ) (hu : u ∈ labels) : V :=
    ⟨labels.idxOf u, List.idxOf_lt_length_iff.mpr hu⟩
  have get_canon (u : ℕ) (hu : u ∈ labels) : labels.get (canon u hu) = u := by
    simpa only [List.get_eq_getElem, canon] using
      List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hu)
  have first_canon (u : ℕ) (hu : u ∈ labels) : isFirst labels (canon u hu) := by
    rw [isFirst, get_canon u hu]
  have first_unique {u v : V} (hu : isFirst labels u) (hv : isFirst labels v)
      (he : orig u = orig v) : u = v := by
    apply Fin.ext
    rw [← hu, ← hv]
    exact congrArg (fun a : Fin i.1 => labels.idxOf a.val) he
  have compare (S : Finset (Fin i.1)) (T : Finset V)
      (h : ∀ u : V, isFirst labels u → (u ∈ T ↔ orig u ∈ S)) :
      cutMass (compressedArc es) (fun u => u ∈ T) = MaxDirectedCut.cutSize i S := by
    rw [cutMass, ← sum_filter]
    simp only [sum_const, nsmul_eq_mul, mul_one, MaxDirectedCut.cutSize]
    refine card_bij (fun p _ => (orig p.1, orig p.2)) ?_ ?_ ?_
    · rintro ⟨u, v⟩ huv
      simp only [mem_filter, mem_univ, true_and, compressedArc, decide_eq_true_eq] at huv
      rcases huv with ⟨⟨hu, hv, he⟩, hU, hV⟩
      exact mem_filter.mpr ⟨mem_univ _, he, (h u hu).mp hU, fun hv' => hV ((h v hv).mpr hv')⟩
    · rintro ⟨u, v⟩ huv ⟨a, b⟩ hab he
      simp only [mem_filter, mem_univ, true_and, compressedArc, decide_eq_true_eq] at huv hab
      exact Prod.ext (first_unique huv.1.1 hab.1.1 (congrArg Prod.fst he))
        (first_unique huv.1.2.1 hab.1.2.1 (congrArg Prod.snd he))
    · rintro ⟨u, v⟩ huv
      obtain ⟨_, he, huS, hvS⟩ := mem_filter.mp huv
      have he' : (u.val, v.val) ∈ es := he
      obtain ⟨hu, hv⟩ := endpoints_mem he'
      let U := canon u.val hu
      let W := canon v.val hv
      have hU : orig U = u := Fin.ext (get_canon u.val hu)
      have hW : orig W = v := Fin.ext (get_canon v.val hv)
      have hU' : isFirst labels U := first_canon u.val hu
      have hW' : isFirst labels W := first_canon v.val hv
      refine ⟨(U, W), mem_filter.mpr ⟨mem_univ _, ?_⟩, Prod.ext hU hW⟩
      refine ⟨decide_eq_true_eq.mpr ⟨hU', hW', ?_⟩, (h U hU').mpr (hU ▸ huS),
        fun he => hvS (hW ▸ (h W hW').mp he)⟩
      change (labels.get U, labels.get W) ∈ es
      rw [show labels.get U = u.val from get_canon u.val hu,
        show labels.get W = v.val from get_canon v.val hv]
      exact he'
  constructor
  · rintro ⟨S, hs⟩
    let T : Finset V := univ.filter fun u => orig u ∈ S
    refine ⟨T, ?_⟩
    rw [compare S T (fun u _ => by simp [T])]
    exact hs
  · rintro ⟨T, ht⟩
    let T' := T.filter (isFirst labels)
    let S := T'.image orig
    refine ⟨S, ?_⟩
    rw [← compare S T ?_]
    · exact ht
    · intro u hu
      simp only [S, T', mem_image, mem_filter]
      refine ⟨fun h => ⟨u, ⟨h, hu⟩, rfl⟩, ?_⟩
      rintro ⟨v, ⟨hv, hv'⟩, he⟩
      exact (first_unique hv' hu he) ▸ hv

/-! ### Bounded tabulation over encoded data -/

open ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding
open FrameLoop StreamScan
open KeyTheorems.PHCollapse (polyConst polyLengthLe polySize)

private abbrev Bits := List Bool
private abbrev tally (n : ℕ) : Bits := List.replicate n false
private abbrev Unary (f : Bits → ℕ) : Prop := IsPolyTime fun x => tally (f x)

private theorem tally_length {f : Bits → Bits} (h : IsPolyTime f) :
    Unary fun x => (f x).length := by
  simpa [Function.comp_def] using h.comp (polySize Polynomial.X)

private theorem tally_const (n : ℕ) : Unary fun _ => n := polyConst (tally n)

private theorem tally_add {f g : Bits → ℕ} (hf : Unary f) (hg : Unary g) :
    Unary fun x => f x + g x := by
  change IsPolyTime (fun x => List.replicate (f x + g x) false)
  simpa only [List.replicate_add] using polyAppend hf hg

private theorem flatten_tally {α : Type} (as : List α) (f : α → ℕ) :
    as.flatMap (fun a => tally (f a)) = tally ((as.map f).sum) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [List.flatMap_cons, ih, List.map_cons, List.sum_cons]
    exact (List.replicate_add _ _ _).symm

private theorem tally_mul {f g : Bits → ℕ} (hf : Unary f) (hg : Unary g) :
    Unary fun x => f x * g x := by
  convert polyFlatMapRange hf (f := fun x _ => tally (g x)) (polyAfterFrame.comp hg) using 2 with x
  simp [flatten_tally, List.map_const']

private theorem length_le_raw {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun x => decide ((g x).length ≤ (f x).length) :=
  (polyPair hf hg).comp polyLengthLe

private theorem tally_le {f g : Bits → ℕ} (hf : Unary f) (hg : Unary g) :
    IsPolyTime fun x => decide (f x ≤ g x) := by
  simpa only [List.length_replicate] using length_le_raw hg hf

private theorem tally_index : Unary fun x => (firstFrame x).length := tally_length polyFirstFrame

private theorem tally_encode {f : Bits → ℕ} (hf : Unary f) :
    IsPolyTime fun x => encodeNat (f x) := by
  convert (hf.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame using 2 with x
  simp only [Function.comp_apply, List.length_replicate]
  simpa only [List.append_nil] using (firstFrame_delimit (encodeNat (f x)) []).symm

private theorem tally_sub {f g : Bits → ℕ} (hf : Unary f) (hg : Unary g) :
    Unary fun x => f x - g x := by
  let out (x : Bits) (i : ℕ) := if g x ≤ i then [false] else []
  have hp : IsPolyTime fun s => out (afterFrame s) (firstFrame s).length :=
    by simpa only [out, decide_eq_true_eq, Function.comp_apply] using
      polyIte (tally_le (polyAfterFrame.comp hg) tally_index) (polyConst [false]) (polyConst [])
  have count (a b : ℕ) :
      (List.range a).flatMap (fun i => if b ≤ i then [false] else []) = tally (a - b) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih]
      by_cases h : b ≤ a
      · rw [ite_eq_left h, show a + 1 - b = (a - b) + 1 by omega]
        exact (List.replicate_add (a - b) 1 false).symm
      · simp [h, show a + 1 - b = a - b by omega]
  convert polyFlatMapRange hf hp using 2 with x
  exact (count (f x) (g x)).symm

private theorem tabulate_fin {n : ℕ} {f : ℕ → Bits} {g : Fin n → Bits}
    (h : ∀ i : Fin n, f i.val = g i) :
    (List.range n).flatMap f = (List.finRange n).flatMap g := by
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
  simp only [h]

private theorem sum_tally {n : ℕ} (f : Fin n → ℕ) :
    ((List.finRange n).flatMap (fun i => tally (f i))) = tally (∑ i, f i) := by
  rw [flatten_tally, ← List.sum_toFinset f (List.nodup_finRange n)]
  congr 2
  ext i
  simp

private theorem tally_sum {n : Bits → ℕ} {f : Bits → ℕ → ℕ} (hn : Unary n)
    (hf : Unary fun x => f (afterFrame x) (firstFrame x).length) :
    Unary fun x => ∑ i : Fin (n x), f x i.val := by
  convert polyFlatMapRange hn (f := fun x i => tally (f x i)) hf using 2 with x
  rw [tabulate_fin (g := fun i => tally (f x i.val)) (fun _ => rfl), sum_tally]

private theorem tally_unitCost {n : Bits → ℕ} (hn : Unary n) :
    Unary fun x => unitCost (n x) :=
  tally_sum hn (tally_add tally_index (tally_const 1))

private theorem tally_fullCost {n : Bits → ℕ} (hn : Unary n) :
    Unary fun x => fullCost (n x) := by
  have hi : Unary fun s => (firstFrame (afterFrame s)).length :=
    polyAfterFrame.comp tally_index
  have hj := tally_index
  have hmax : Unary fun s => max (firstFrame (afterFrame s)).length (firstFrame s).length := by
    convert polyIte (tally_le hi hj) hj hi using 2 with s
    simp only [decide_eq_true_eq]
    split
    · rw [max_eq_right (by assumption)]
    · rw [max_eq_left (le_of_not_ge (by assumption))]
  have h := tally_sum (f := fun x i => ∑ j : Fin (n x), (max i j.val + 1)) hn
    (tally_sum (f := fun s j => max (firstFrame s).length j + 1)
      (polyAfterFrame.comp hn) (tally_add hmax (tally_const 1)))
  simpa only [fullCost, Fintype.sum_prod_type, Function.comp_apply] using h

private def every (n : ℕ) (p : ℕ → Bool) : Bool :=
  ((List.range n).flatMap fun j => if p j then [] else [false]).isEmpty

private theorem every_true {n : ℕ} {p : ℕ → Bool} :
    every n p = true ↔ ∀ j : Fin n, p j.val = true := by
  simp only [every, List.isEmpty_iff, List.flatMap_eq_nil_iff, List.mem_range]
  have he (j : ℕ) : (if p j then ([] : Bits) else [false]) = [] ↔ p j = true := by
    cases p j <;> simp
  simp only [he]
  constructor
  · exact fun h j => h j.val j.isLt
  · exact fun h j hj => h ⟨j, hj⟩

private theorem polyEvery {n : Bits → ℕ} {p : Bits → ℕ → Bool} (hn : Unary n)
    (hp : IsPolyTime fun s => p (afterFrame s) (firstFrame s).length) :
    IsPolyTime fun x => every (n x) (p x) :=
  (polyFlatMapRange hn (polyIte hp (polyConst []) (polyConst [false]))).comp polyIsEmpty

private def collect (n : ℕ) (p : ℕ → Bool) : Bits :=
  (List.range n).flatMap fun j => if p j then [false] else []

private theorem polyCollect {n : Bits → ℕ} {p : Bits → ℕ → Bool} (hn : Unary n)
    (hp : IsPolyTime fun s => p (afterFrame s) (firstFrame s).length) :
    IsPolyTime fun x => collect (n x) (p x) :=
  polyFlatMapRange hn (polyIte hp (polyConst [false]) (polyConst []))

private theorem collect_below (n k : ℕ) :
    collect n (fun j => decide (j < k)) = tally (min n k) := by
  induction n with
  | zero => simp [collect]
  | succ n ih =>
    rw [collect, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    change collect n _ ++ _ = _
    rw [ih]
    by_cases hk : n < k
    · simp [hk, min_eq_left hk.le, List.replicate_add]
    · simp [hk, min_eq_right (Nat.le_of_not_gt hk),
        min_eq_right ((Nat.le_of_not_gt hk).trans (Nat.le_succ n))]

private theorem encode_chunks {α : Type} [BitstringEncoding α] (xs : List α) :
    bitEncode xs = xs.flatMap (fun a => delimit (bitEncode a)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change delimit (bitEncode a) ++ bitEncode xs = _
    rw [List.flatMap_cons, ih]

private theorem encode_append {α : Type} [BitstringEncoding α] (xs ys : List α) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  simp only [encode_chunks, List.flatMap_append]

/-! ### Parsing and renumbering the directed cut instance -/

open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open Cslib.Complexity.FramedCNF.NormalizeMachine (isPolyTime_normalizeNat)

private def rawArcs (x : Bits) := firstFrame (afterFrame x)
private def rawK (x : Bits) := afterFrame (afterFrame x)

private theorem polyRawArcs : IsPolyTime rawArcs := polyAfterFrame.comp polyFirstFrame
private theorem polyRawK : IsPolyTime rawK := polyAfterFrame.comp polyAfterFrame

private def countFrames (x : Bits) : ℕ := (marks [false] x).length

private theorem tally_countFrames {f : Bits → Bits} (h : IsPolyTime f) :
    Unary fun x => countFrames (f x) :=
  tally_length (h.comp (polyBlocks _ _ _))

private theorem countFrames_decode {α : Type} [BitstringEncoding α] {s : Bits} {xs : List α}
    (h : bitDecode s = some xs) : countFrames s = xs.length := by
  change (undelimitBlocks s).bind (List.mapM bitDecode) = some xs at h
  obtain ⟨ps, hp, hx⟩ := Option.bind_eq_some_iff.mp h
  rw [countFrames, blocks_decode_sound hp, marks_frames, List.flatten_replicate_singleton,
    List.length_replicate]
  exact (List.mapM_eq_some_iff_forall₂.mp hx).length_eq

private def atFrame (x : Bits) (i : ℕ) : Bits := frameAt (encodeNat i) x

private theorem polyAtFrame {f : Bits → Bits} {i : Bits → ℕ}
    (hf : IsPolyTime f) (hi : Unary i) : IsPolyTime fun s => atFrame (f s) (i s) :=
  polyFrameAt (tally_encode hi) hf

private theorem atFrame_decode {α : Type} [BitstringEncoding α] {s : Bits} {xs : List α}
    (h : bitDecode s = some xs) (i : Fin xs.length) :
    bitDecode (atFrame s i.val) = some (xs.get i) := by
  simpa only [List.get_eq_getElem, atFrame, decode_encodeNat] using
    (frameAt_decode (j := encodeNat i.val) h (by simpa only [decode_encodeNat] using i.isLt))

private theorem decode_values {s : Bits} {a b : ℕ}
    (h : bitDecode s = some (a, b)) :
    decodeNat (firstFrame s) = a ∧ decodeNat (afterFrame s) = b := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  exact ⟨Option.some.inj h₁, Option.some.inj h₂⟩

private def rawLabels (x : Bits) : Bits :=
  let es := rawArcs x
  (List.range (countFrames es)).flatMap fun j =>
    let p := atFrame es j
    delimit (normalizeNat (firstFrame p)) ++ delimit (normalizeNat (afterFrame p))

private theorem polyRawLabels : IsPolyTime rawLabels := by
  have hp := polyAtFrame (polyAfterFrame.comp polyRawArcs) tally_index
  exact polyFlatMapRange (tally_countFrames polyRawArcs)
    (polyAppend (((hp.comp polyFirstFrame).comp isPolyTime_normalizeNat).comp polyDelimit)
      (((hp.comp polyAfterFrame).comp isPolyTime_normalizeNat).comp polyDelimit))

private theorem rawLabels_encode {x : Bits} {es : List (ℕ × ℕ)}
    (he : bitDecode (rawArcs x) = some es) :
    rawLabels x = bitEncode (endpointLabels es) := by
  simp only [rawLabels]
  rw [countFrames_decode he, tabulate_fin (g := fun j =>
    delimit (bitEncode (es.get j).1) ++ delimit (bitEncode (es.get j).2))]
  · rw [endpointLabels, encode_chunks, List.flatMap_assoc]
    conv_rhs =>
      arg 2
      rw [← List.map_get_finRange es]
    simp only [List.flatMap_map, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  · intro j
    obtain ⟨h₁, h₂⟩ := decode_values (atFrame_decode he j)
    simp only [normalizeNat_eq_encode_decode, h₁, h₂]
    rfl

private def validRow (x : Bits) (i : ℕ) : Bool :=
  let p := atFrame (rawArcs x) i
  let n := decodeNat (firstFrame x)
  let a := decodeNat (firstFrame p)
  let b := decodeNat (afterFrame p)
  decide (a < n) && decide (b < n) && !decide (a = b) &&
    every i (fun j =>
      let q := atFrame (rawArcs x) j
      !(decide (a = decodeNat (firstFrame q)) && decide (b = decodeNat (afterFrame q))))

private theorem polyValidRow :
    IsPolyTime fun s => validRow (afterFrame s) (firstFrame s).length := by
  have hp := polyAtFrame (polyAfterFrame.comp polyRawArcs) tally_index
  have hn := polyAfterFrame.comp polyFirstFrame
  have ha := hp.comp polyFirstFrame
  have hb := hp.comp polyAfterFrame
  have hq := polyAtFrame ((polyAfterFrame.comp polyAfterFrame).comp polyRawArcs) tally_index
  have hdistinct := polyNotB (combine Bool.and
    (polyNatEq (polyAfterFrame.comp ha) (hq.comp polyFirstFrame))
    (polyNatEq (polyAfterFrame.comp hb) (hq.comp polyAfterFrame)))
  exact combine Bool.and (combine Bool.and (combine Bool.and (polyNatLt ha hn)
    (polyNatLt hb hn)) (polyNotB (polyNatEq ha hb))) (polyEvery tally_index hdistinct)

private def validInput (x : Bits) : Bool :=
  (bitDecode (α := MaxDirectedCutInstance) x).isSome &&
    decide (0 < decodeNat (rawK x)) && every (countFrames (rawArcs x)) (validRow x)

private theorem polyValidInput : IsPolyTime validInput := by
  have p := polyDecodable_nat
  have hp : PolyDecodable MaxDirectedCutInstance :=
    polyDecodable_prod p (polyDecodable_prod (polyDecodable_list (polyDecodable_prod p p)) p)
  have hid : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  exact combine Bool.and (combine Bool.and (hp _ hid)
    (polyNatLt (polyConst []) polyRawK))
    (polyEvery (tally_countFrames polyRawArcs) polyValidRow)

private theorem rawFields {x : Bits} {i : MaxDirectedCutInstance}
    (h : bitDecode x = some i) :
    decodeNat (firstFrame x) = i.1 ∧ bitDecode (rawArcs x) = some i.2.1 ∧
      decodeNat (rawK x) = i.2.2 := by
  obtain ⟨hn, hr⟩ := decode_pair_fields h
  obtain ⟨he, hk⟩ := decode_pair_fields hr
  exact ⟨Option.some.inj hn, he, Option.some.inj hk⟩

private theorem validInput_correct {x : Bits} {i : MaxDirectedCutInstance}
    (hx : bitDecode x = some i) :
    validInput x = true ↔ MaxDirectedCut.WellFormed i := by
  obtain ⟨hn, he, hk⟩ := rawFields hx
  let es := i.2.1
  have row (j : Fin es.length) : validRow x j.val = true ↔
      (es.get j).1 < i.1 ∧ (es.get j).2 < i.1 ∧ (es.get j).1 ≠ (es.get j).2 ∧
        ∀ t : Fin j.val, es.get ⟨t.val, t.isLt.trans j.isLt⟩ ≠ es.get j := by
    obtain ⟨ha, hb⟩ := decode_values (atFrame_decode he j)
    simp only [validRow, hn, ha, hb, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not, every_true, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun t => ?_
    let T : Fin es.length := ⟨t.val, t.isLt.trans j.isLt⟩
    obtain ⟨hc, hd⟩ := decode_values (atFrame_decode he T)
    change _ ↔ es.get T ≠ es.get j
    rw [show t.val = T.val from rfl, hc, hd, Bool.eq_false_iff, ne_eq, ne_eq, not_iff_not]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun h => Prod.ext h.1.symm h.2.symm, fun h =>
      ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩⟩
  simp only [validInput, hx, Option.isSome_some, Bool.true_and, hk, Bool.and_eq_true,
    decide_eq_true_eq, countFrames_decode he, every_true, row, MaxDirectedCut.WellFormed]
  have nodup :
      (∀ j : Fin es.length, ∀ t : Fin j.val, es.get ⟨t.val, t.isLt.trans j.isLt⟩ ≠ es.get j) ↔
        es.Nodup := by
    rw [List.nodup_iff_injective_get]
    constructor
    · intro h u v huv
      rcases lt_trichotomy u.val v.val with he | he | he
      · exact (h v ⟨u.val, he⟩ huv).elim
      · exact Fin.ext he
      · exact (h u ⟨v.val, he⟩ huv.symm).elim
    · intro h j t ht
      have eq := congrArg (Fin.val (n := es.length)) (h ht)
      exact t.isLt.ne eq
  have memSpec (P : ℕ × ℕ → Prop) :
      (∀ p ∈ es, P p) ↔ ∀ j : Fin es.length, P (es.get j) := by
    constructor
    · exact fun h j => h _ (List.get_mem es j)
    · intro h p hp
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
      exact h ⟨j, hj⟩
  have hm := memSpec (fun p => p.1 < i.1 ∧ p.2 < i.1 ∧ p.1 ≠ p.2)
  constructor
  · rintro ⟨hk, hr⟩
    exact ⟨⟨nodup.mp fun j => (hr j).2.2.2,
      hm.mpr fun j => ⟨(hr j).1, (hr j).2.1, (hr j).2.2.1⟩⟩, hk⟩
  · rintro ⟨⟨hd, hr⟩, hk⟩
    refine ⟨hk, fun j => ?_⟩
    obtain ⟨ha, hb, hne⟩ := hm.mp hr j
    exact ⟨ha, hb, hne, nodup.mpr hd j⟩

private def firstLabel (labels : Bits) (i : ℕ) : Bool :=
  every i fun j => !decide (decodeNat (atFrame labels j) = decodeNat (atFrame labels i))

private theorem polyFirstLabel :
    IsPolyTime fun x => firstLabel (afterFrame x) (firstFrame x).length := by
  have ha := polyAtFrame (polyAfterFrame.comp polyAfterFrame) tally_index
  have hb := polyAtFrame (polyAfterFrame.comp polyAfterFrame) (polyAfterFrame.comp tally_index)
  exact polyEvery tally_index (polyNotB (polyNatEq ha hb))

private theorem decode_atNat {s : Bits} {xs : List ℕ} (h : bitDecode s = some xs)
    (i : Fin xs.length) : decodeNat (atFrame s i.val) = xs.get i :=
  Option.some.inj (atFrame_decode h i)

private theorem firstLabel_correct {s : Bits} {xs : List ℕ} (h : bitDecode s = some xs)
    (i : Fin xs.length) : firstLabel s i.val = true ↔ isFirst xs i := by
  rw [firstLabel, every_true, isFirst]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decode_atNat h i]
  have get (j : Fin i.val) : decodeNat (atFrame s j.val) = xs[j.val]'(j.isLt.trans i.isLt) :=
    decode_atNat h ⟨j.val, j.isLt.trans i.isLt⟩
  simp only [get]
  have hm := List.get_mem xs i
  have ht (n : ℕ) :
      xs.get i ∈ xs.take n ↔ ∃ j, ∃ hj : j < xs.length, j < n ∧ xs[j] = xs.get i := by
    constructor
    · intro he
      obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp he
      have hj' : j < n ∧ j < xs.length := by simpa using hj
      exact ⟨j, hj'.2, hj'.1, List.getElem_take.symm.trans he⟩
    · rintro ⟨j, hj, hn, he⟩
      have hj' : j < (xs.take n).length := by simp [hj, hn]
      have eq : (xs.take n)[j]'hj' = xs[j] := List.getElem_take
      rw [← he, ← eq]
      exact List.getElem_mem hj'
  have hle : xs.idxOf (xs.get i) ≤ i.val := by
    have hin : xs.get i ∈ xs.take (i.val + 1) := (ht _).mpr
      ⟨i.val, i.isLt, Nat.lt_succ_self _, rfl⟩
    exact Nat.le_of_lt_succ ((List.mem_take_iff_idxOf_lt hm).mp hin)
  constructor
  · intro hno
    apply le_antisymm hle
    by_contra! hlt
    obtain ⟨j, hj, hj', eq⟩ := (ht _).mp ((List.mem_take_iff_idxOf_lt hm).mpr hlt)
    exact hno ⟨j, hj'⟩ eq
  · intro hidx j he
    have hin : xs.get i ∈ xs.take i.val := (ht _).mpr
      ⟨j.val, j.isLt.trans i.isLt, j.isLt, he⟩
    exact (ne_of_lt ((List.mem_take_iff_idxOf_lt hm).mp hin)) hidx

private def matchesArc (p q : Bits) : Bool :=
  decide (decodeNat (firstFrame p) = decodeNat (firstFrame q)) &&
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame q))

private theorem polyMatchesArc :
    IsPolyTime fun s => matchesArc (firstFrame s) (afterFrame s) :=
  combine Bool.and (polyNatEq (polyFirstFrame.comp polyFirstFrame)
    (polyAfterFrame.comp polyFirstFrame)) (polyNatEq (polyFirstFrame.comp polyAfterFrame)
      (polyAfterFrame.comp polyAfterFrame))

private def rawEdge (x : Bits) (u v : ℕ) : Bool :=
  let labels := rawLabels x
  let p := delimit (atFrame labels u) ++ atFrame labels v
  decide (u < countFrames labels) && decide (v < countFrames labels) &&
    firstLabel labels u && firstLabel labels v && anyF matchesArc p (rawArcs x)

private theorem polyRawEdge :
    IsPolyTime fun s => rawEdge (afterFrame (afterFrame s))
      (firstFrame (afterFrame s)).length (firstFrame s).length := by
  let x := afterFrame ∘ afterFrame
  have hx : IsPolyTime x := polyAfterFrame.comp polyAfterFrame
  have hls := hx.comp polyRawLabels
  have hu : Unary fun s => (firstFrame (afterFrame s)).length := polyAfterFrame.comp tally_index
  have hv := tally_index
  have hl := tally_countFrames hls
  have lt {f : Bits → ℕ} (hf : Unary f) :
      IsPolyTime fun s => decide (f s < countFrames (rawLabels (x s))) :=
    by
      convert polyNotB (tally_le hl hf) using 2 with s
      apply Bool.eq_iff_iff.mpr
      simp [not_le]
  have ha := (polyPack (polyAfterFrame.comp polyFirstFrame) hls).comp polyFirstLabel
  have hb := (polyPack polyFirstFrame hls).comp polyFirstLabel
  have hc := polyAnyF polyMatchesArc (polyPack (polyAtFrame hls hu) (polyAtFrame hls hv))
    (hx.comp polyRawArcs)
  convert combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (lt hu) (lt hv)) ha) hb) hc using 2 with s
  simp only [rawEdge, x, Function.comp_apply, firstFrame_delimit, afterFrame_delimit]

private theorem rawEdge_correct {x : Bits} {es : List (ℕ × ℕ)}
    (he : bitDecode (rawArcs x) = some es) {l : ℕ}
    (u v : Fin ((endpointLabels es).length + l)) :
    rawEdge x u.val v.val = enlargedArc (compressedArc es) u v := by
  have hl : bitDecode (rawLabels x) = some (endpointLabels es) := by
    rw [rawLabels_encode he, bitDecode_bitEncode]
  simp only [rawEdge, countFrames_decode hl, enlargedArc]
  by_cases hu : u.val < (endpointLabels es).length
  · by_cases hv : v.val < (endpointLabels es).length
    · let U : Fin (endpointLabels es).length := ⟨u.val, hu⟩
      let V : Fin (endpointLabels es).length := ⟨v.val, hv⟩
      have hm : anyF matchesArc (delimit (atFrame (rawLabels x) U.val) ++
          atFrame (rawLabels x) V.val) (rawArcs x) = true ↔
          ((endpointLabels es).get U, (endpointLabels es).get V) ∈ es := by
        rw [anyF_decode (Q := fun p => decide
          (((endpointLabels es).get U, (endpointLabels es).get V) = p)) he]
        · simp only [List.any_eq_true, decide_eq_true_eq]
          exact ⟨fun ⟨p, hp, eq⟩ => eq ▸ hp, fun h => ⟨_, h, rfl⟩⟩
        · intro q p hp
          obtain ⟨ha, hb⟩ := decode_values hp
          apply Bool.eq_iff_iff.mpr
          simp only [matchesArc, firstFrame_delimit, afterFrame_delimit, ha, hb,
            decode_atNat hl U, decode_atNat hl V, Bool.and_eq_true, decide_eq_true_eq, Prod.ext_iff]
      rw [Bool.eq_iff_iff]
      have hU := firstLabel_correct hl U
      have hV := firstLabel_correct hl V
      change (_ && _ && firstLabel _ U.val && firstLabel _ V.val && _) = true ↔ _
      simp only [hu, hv, dite_true, decide_true, Bool.true_and, Bool.and_eq_true,
        hU, hV, hm, compressedArc, decide_eq_true_eq, isFirst, U, V, and_assoc]
    · simp [hu, hv]
  · simp [hu]

/-! ### Output construction and the reduction -/

private theorem jobList_replicate (n m : ℕ) :
    jobList n m = List.replicate (n * (m + 1)) (1, 1) ++ List.replicate (n * n) (1, 2) := by
  apply List.ext_getElem (by simp [jobList])
  intro i hi _
  let k : Fin (n * (m + 1) + n * n) := ⟨i, by simpa [jobList] using hi⟩
  have h : (jobIndex n m ((jobIndex n m).symm k)).val = i :=
    congrArg Fin.val ((jobIndex n m).apply_symm_apply k)
  simp only [jobList, List.getElem_ofFn]
  change unitJob ((jobIndex n m).symm k) = _
  generalize (jobIndex n m).symm k = j at h ⊢
  cases j with
  | inl p =>
    have hp := (finProdFinEquiv p).isLt
    change (finProdFinEquiv p).val = i at h
    rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
    rfl
  | inr p =>
    change n * (m + 1) + (finProdFinEquiv p).val = i at h
    rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
    rfl

private def oldCount (x : Bits) := countFrames (rawLabels x)
private def vertexCount (x : Bits) := oldCount x + gap (oldCount x)
private def padCount (x : Bits) := overhead (vertexCount x)

private theorem tally_oldCount : Unary oldCount := tally_countFrames polyRawLabels

private theorem tally_gap {f : Bits → ℕ} (hf : Unary f) : Unary fun x => gap (f x) :=
  tally_add (tally_mul hf (tally_mul hf hf)) (tally_const 1)

private theorem tally_vertexCount : Unary vertexCount :=
  tally_add tally_oldCount (tally_gap tally_oldCount)

private theorem tally_padCount : Unary padCount :=
  tally_mul (tally_mul tally_vertexCount tally_vertexCount)
    (tally_mul tally_vertexCount (tally_mul tally_vertexCount tally_vertexCount))

private def repeatJob (count : ℕ) (weight : ℕ) : Bits :=
  (List.range count).flatMap fun _ => delimit (bitEncode ((1, weight) : ℕ × ℕ))

private theorem polyRepeatJob {n : Bits → ℕ} (hn : Unary n) (weight : ℕ) :
    IsPolyTime fun x => repeatJob (n x) weight :=
  polyFlatMapRange (f := fun _ _ => delimit (bitEncode ((1, weight) : ℕ × ℕ))) hn
    (polyConst (delimit (bitEncode ((1, weight) : ℕ × ℕ))))

private theorem repeatJob_correct (n w : ℕ) : repeatJob n w = bitEncode
    (List.replicate n ((1, w) : ℕ × ℕ)) := by
  have h : (List.range n).map (fun _ => ((1, w) : ℕ × ℕ)) = List.replicate n (1, w) := by
    simp
  rw [← h, encode_chunks, List.flatMap_map]
  rfl

private def rawJobs (x : Bits) : Bits :=
  repeatJob (vertexCount x * (padCount x + 1)) 1 ++
    repeatJob (vertexCount x * vertexCount x) 2

private theorem polyRawJobs : IsPolyTime rawJobs :=
  polyAppend (polyRepeatJob (tally_mul tally_vertexCount
    (tally_add tally_padCount (tally_const 1))) 1)
    (polyRepeatJob (tally_mul tally_vertexCount tally_vertexCount) 2)

private def encodeEdge (a b : ℕ) := delimit (bitEncode (a, b))

private theorem polyEncodeEdge {a b : Bits → ℕ} (ha : Unary a) (hb : Unary b) :
    IsPolyTime fun x => encodeEdge (a x) (b x) :=
  (polyPack (tally_encode ha) (tally_encode hb)).comp polyDelimit

private def vid (m u j : ℕ) := j + (m + 1) * u
private def pid (n m u v : ℕ) := n * (m + 1) + (v + n * u)

private def emitRow (x : Bits) (u : ℕ) : Bits :=
  let n := vertexCount x
  let m := padCount x
  ((List.range m).flatMap fun j => encodeEdge (vid m u j) (vid m u m)) ++
    (List.range n).flatMap fun v =>
      encodeEdge (vid m u m) (pid n m u v) ++
        (if rawEdge x u v then [] else encodeEdge (vid m v m) (pid n m u v))

private def rawEdges (x : Bits) : Bits :=
  (List.range (vertexCount x)).flatMap (emitRow x)

private theorem polyRawEdges : IsPolyTime rawEdges := by
  have hx := polyAfterFrame.comp polyAfterFrame
  have hn := hx.comp tally_vertexCount
  have hm := hx.comp tally_padCount
  have hM := tally_add hm (tally_const 1)
  have hu := polyAfterFrame.comp tally_index
  have hv := tally_index
  have hU := tally_mul hM hu
  have hV := tally_mul hM hv
  have hEndU := tally_add hm hU
  have hEndV := tally_add hm hV
  have hPair := tally_add (tally_mul hn hM) (tally_add hv (tally_mul hn hu))
  exact polyFlatMapRange (f := emitRow) tally_vertexCount (polyAppend
    (polyFlatMapRange (f := fun s j =>
      encodeEdge (vid (padCount (afterFrame s)) (firstFrame s).length j)
        (vid (padCount (afterFrame s)) (firstFrame s).length (padCount (afterFrame s))))
      (polyAfterFrame.comp tally_padCount) (polyEncodeEdge (tally_add hv hU) hEndU))
    (polyFlatMapRange (polyAfterFrame.comp tally_vertexCount) (polyAppend
      (polyEncodeEdge hEndU hPair)
      (polyIte polyRawEdge (polyConst []) (polyEncodeEdge hEndV hPair)))))

private theorem rawCounts {x : Bits} {es : List (ℕ × ℕ)} (he : bitDecode (rawArcs x) = some es) :
    oldCount x = (endpointLabels es).length :=
  countFrames_decode (by rw [rawLabels_encode he, bitDecode_bitEncode])

private theorem rawEdges_correct (x : Bits) :
    rawEdges x = bitEncode (edgeList (m := padCount x) (n := vertexCount x)
      (fun u v => rawEdge x u.val v.val)) := by
  let n := vertexCount x
  let m := padCount x
  change ((List.range n).flatMap (emitRow x)) = _
  rw [tabulate_fin (g := fun u : Fin n => emitRow x u.val) (fun _ => rfl), encode_chunks]
  unfold edgeList
  rw [List.flatMap_assoc]
  apply congrArg ((List.finRange n).flatMap)
  funext u
  simp only [emitRow, List.flatMap_append, List.flatMap_map]
  congr 1
  · rw [tabulate_fin (g := fun j : Fin m => encodeEdge (vid m u.val j.val) (vid m u.val m))
      (fun _ => rfl)]
    rfl
  · rw [List.flatMap_assoc, tabulate_fin (g := fun v : Fin n =>
      encodeEdge (vid m u.val m) (pid n m u.val v.val) ++
        (if rawEdge x u.val v.val then [] else encodeEdge (vid m v.val m) (pid n m u.val v.val)))
      (fun _ => rfl)]
    apply congrArg ((List.finRange n).flatMap)
    funext v
    by_cases h : rawEdge x u.val v.val = true <;> simp only [h, Bool.false_eq_true, ↓reduceIte,
      List.flatMap_cons, List.flatMap_nil, List.append_nil] <;> rfl

private def cap (x : Bits) := oldCount x * oldCount x + 1
private def cappedK (x : Bits) := min (cap x) (decodeNat (rawK x))

private theorem tally_cappedK : Unary cappedK := by
  have hc : Unary cap :=
    tally_add (tally_mul tally_oldCount tally_oldCount) (tally_const 1)
  have hlt := polyNatLt (tally_encode tally_index) (polyAfterFrame.comp polyRawK)
  have ht := polyCollect hc (p := fun x j => decide (j < decodeNat (rawK x))) (by
    simpa only [decode_encodeNat, Function.comp_apply] using hlt)
  convert ht using 2 with x
  exact (collect_below _ _).symm

private def demand (x : Bits) := gap (oldCount x) * cappedK x

private theorem tally_demand : Unary demand := tally_mul (tally_gap tally_oldCount) tally_cappedK

private def rawBound (x : Bits) := fullCost (vertexCount x) - demand x

private def budget (x : Bits) :=
  let n := vertexCount x
  let m := padCount x
  unitCost (n * (m + 1) + n * n) + (m + 1) * rawBound x + m

private theorem tally_budget : Unary budget := by
  have hM := tally_add tally_padCount (tally_const 1)
  have hn := tally_vertexCount
  have hb := tally_sub (tally_fullCost hn) tally_demand
  exact tally_add (tally_add
    (tally_unitCost (tally_add (tally_mul hn hM) (tally_mul hn hn)))
    (tally_mul hM hb)) tally_padCount

private def reduceCut (x : Bits) : Bits :=
  if validInput x && decide (demand x ≤ fullCost (vertexCount x)) then
    delimit (rawJobs x) ++ (delimit (rawEdges x) ++ encodeNat (budget x))
  else []

private theorem polyReduceCut : IsPolyTime reduceCut :=
  polyIte (combine Bool.and polyValidInput
    (tally_le tally_demand (tally_fullCost tally_vertexCount)))
    (polyPack polyRawJobs (polyPack polyRawEdges (tally_encode tally_budget))) (polyConst [])

private theorem reduced_vertexCount {x : Bits} {es : List (ℕ × ℕ)}
    (he : bitDecode (rawArcs x) = some es) :
    vertexCount x = (endpointLabels es).length + gap (endpointLabels es).length := by
  simp only [vertexCount, rawCounts he]

private theorem rawTarget (x : Bits) :
    delimit (rawJobs x) ++ (delimit (rawEdges x) ++ encodeNat (budget x)) =
      bitEncode (target (fun u v : Fin (vertexCount x) => rawEdge x u.val v.val) (rawBound x)) := by
  change _ = delimit (bitEncode (jobList (vertexCount x) (padCount x))) ++
    (delimit (bitEncode (edgeList (m := padCount x)
      (fun u v : Fin (vertexCount x) => rawEdge x u.val v.val))) ++ encodeNat (budget x))
  rw [rawJobs, repeatJob_correct, repeatJob_correct, jobList_replicate, encode_append,
    rawEdges_correct]

private theorem cut_acceptance {x : Bits} {i : MaxDirectedCutInstance}
    (hx : bitDecode x = some i) (hi : MaxDirectedCut.WellFormed i) :
    MaxDirectedCut.MaxDirectedCutFeasible i ↔
      ∃ r : Fin (vertexCount x) ≃ Fin (vertexCount x),
        demand x ≤ distance (fun u v => rawEdge x u.val v.val) r := by
  obtain ⟨_, he, hk⟩ := rawFields hx
  have hr := rawCounts he
  let es := i.2.1
  let n := (endpointLabels es).length
  let g := compressedArc es
  rw [compressed_cut_iff i (fun p hp => ⟨(hi.1.2 p hp).1, (hi.1.2 p hp).2.1⟩)]
  have H (S : Finset (Fin n)) : cappedK x ≤ cutMass g (fun u => u ∈ S) ↔
      i.2.2 ≤ cutMass g (fun u => u ∈ S) := by
    have hb : cutMass g (fun u => u ∈ S) ≤
        (endpointLabels i.2.1).length * (endpointLabels i.2.1).length :=
      cutMass_bound g (fun u => u ∈ S)
    unfold cappedK cap
    rw [hk, hr]
    omega
  change (∃ S : Finset (Fin n), i.2.2 ≤ cutMass g (fun u => u ∈ S)) ↔ _
  simp only [← H]
  rw [largeDistance_iff_cut]
  have hv : vertexCount x = n + gap n := reduced_vertexCount he
  have hd : demand x = gap n * cappedK x := by simp only [demand, hr, n, es]
  rw [hd, hv]
  have ha : enlargedArc (l := gap n) g =
      fun u v => rawEdge x u.val v.val := by
    funext u v
    exact (rawEdge_correct he u v).symm
  rw [ha]

private theorem reduceCut_correct (x : Bits) :
    maxDirectedCutDec x = precedenceWeightedCompletionUnitLengthsDec (reduceCut x) := by
  cases hx : bitDecode (α := MaxDirectedCutInstance) x with
  | none =>
    have hv : validInput x = false := by simp [validInput, hx]
    simp only [maxDirectedCutDec, hx, reduceCut, hv, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    rfl
  | some i =>
    have hh := validInput_correct hx
    by_cases hi : MaxDirectedCut.WellFormed i
    · have hv := hh.mpr hi
      simp only [maxDirectedCutDec, hx, reduceCut, hv, Bool.true_and, decide_eq_true_eq]
      have ha := cut_acceptance hx hi
      by_cases hb : demand x ≤ fullCost (vertexCount x)
      · rw [ite_eq_left hb, rawTarget]
        simp only [precedenceWeightedCompletionUnitLengthsDec, bitDecode_bitEncode]
        have hn : 0 < vertexCount x := by simp [vertexCount, gap]
        apply decide_eq_decide.mpr
        rw [and_iff_right hi, and_iff_right (target_wellFormed _ _ hn), target_feasible, ha]
        apply exists_congr
        intro r
        have hc := rankCost_add_distance (fun u v => rawEdge x u.val v.val) r
        unfold rawBound
        omega
      · rw [ite_eq_right hb]
        rw [show precedenceWeightedCompletionUnitLengthsDec [] = false from rfl,
          decide_eq_false_iff_not]
        rintro ⟨_, hf⟩
        obtain ⟨r, hr⟩ := ha.mp hf
        have := rankCost_add_distance (fun u v => rawEdge x u.val v.val) r
        omega
    · have hv : validInput x = false := Bool.eq_false_iff.mpr (fun h => hi (hh.mp h))
      simp only [maxDirectedCutDec, hx, hi, false_and, decide_false, reduceCut, hv,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rfl

end Helpers

/-- **SAT reduces to SEQUENCING TO MINIMIZE WEIGHTED COMPLETION TIME when all task lengths are
`1`.** The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS4], comment; Lenstra and
Rinnooy Kan (1978). -/
public theorem satDec_polyManyOneRed_precedenceWeightedCompletionUnitLengths :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec precedenceWeightedCompletionUnitLengthsDec
    := by
  exact Cslib.Complexity.PolyManyOneRed.trans
    MaxDirectedCut.satDec_polyManyOneRed_maxDirectedCut
    ⟨reduceCut, polyReduceCut, reduceCut_correct⟩

end MetaMathlibExt.Complexity.NPComplete.PrecedenceWeightedCompletionUnitLengths
