/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.CoalescingBrownian
import MathlibExt.Probability.Distributions.GaussianCdf

/-!
# Negligibility of the linear edge lengths

`ProbabilityTheory.CoalescingBrownian.edgeLength_negligible` proves convergence in probability
to zero for each scaled linear edge length of a fixed positive size, as in §4.2 of
[Y. Shuai, *The site frequency spectrum for coalescing Brownian motion*](https://arxiv.org/abs/2308.07533v1).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.CoalescingBrownian

section Helpers

variable {n : ℕ}

private abbrev Paths (n : ℕ) := Fin n → ℝ≥0 → ℝ

private def contact (x : Paths n) (i : Fin n) : Set ℝ≥0 :=
  {t | ∃ j < i, x i t = x j t}

private lemma least_contact {x : Paths n} (hx : ∀ j, Continuous (x j)) {i : Fin n}
    (hne : (contact x i).Nonempty) : IsLeast (contact x i) (sInf (contact x i)) := by
  have hc : IsClosed (contact x i) := by
    rw [show contact x i = ⋃ j : Fin n, ⋃ _ : j < i, {t | x i t = x j t} by
      ext t; simp [contact]]
    exact isClosed_iUnion_of_finite fun j ↦
      isClosed_iUnion_of_finite fun _ ↦ isClosed_eq (hx i) (hx j)
  obtain ⟨t, ht⟩ := hne
  obtain ⟨s, hs⟩ := (isCompact_Icc.inter_right hc).exists_isLeast
    (show (Icc 0 t ∩ contact x i).Nonempty from ⟨t, ⟨zero_le, le_rfl⟩, ht⟩)
  have hl : IsLeast (contact x i) s :=
    ⟨hs.1.2, fun u hu ↦ if h : u ≤ t then hs.2 ⟨⟨zero_le, h⟩, hu⟩
      else hs.1.1.2.trans (le_of_not_ge h)⟩
  rwa [hl.csInf_eq]

private noncomputable def target (x : Paths n) (i : Fin n) (t : ℝ≥0) : Fin n := by
  classical
  let τ := sInf (contact x i)
  let hits := Finset.univ.filter fun j ↦ j < i ∧ x i τ = x j τ
  exact if h : hits.Nonempty then if τ ≤ t then hits.min' h else i else i

private lemma attachPath_target (x : Paths n) (i j : Fin n) (t : ℝ≥0) :
    attachPath x i j t = x (if j = i then target x i t else j) t := by
  classical
  by_cases h : j = i
  · subst j
    simp only [attachPath, Function.update_self, ite_true, target]
    change (if h : (Finset.univ.filter fun k ↦ k < i ∧
      x i (sInf (contact x i)) = x k (sInf (contact x i))).Nonempty then
        if sInf (contact x i) ≤ t then _ else _ else _) = _
    split_ifs <;> rfl
  · simp [attachPath, Function.update_of_ne, h]

private lemma target_cases {x : Paths n} (hx : ∀ j, Continuous (x j)) (i : Fin n) :
    (∀ t, target x i t = i ∧ t ∉ contact x i) ∨
      ∃ τ j, IsLeast (contact x i) τ ∧ j < i ∧ x i τ = x j τ ∧
        ∀ t, target x i t = if τ ≤ t then j else i := by
  classical
  by_cases hne : (contact x i).Nonempty
  · have hτ := least_contact hx hne
    let τ := sInf (contact x i)
    let H := Finset.univ.filter fun j ↦ j < i ∧ x i τ = x j τ
    have hH : H.Nonempty := by
      obtain ⟨j, hj, he⟩ := hτ.1
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, he⟩⟩
    have hj := (Finset.mem_filter.mp (Finset.min'_mem H hH)).2
    exact Or.inr ⟨τ, H.min' hH, hτ, hj.1, hj.2, fun _ ↦ dite_eq_left hH⟩
  · left
    intro t
    have hnone (s : ℝ≥0) : s ∉ contact x i := fun hs ↦ hne ⟨s, hs⟩
    refine ⟨dite_eq_right (fun ⟨j, hj⟩ ↦ ?_), hnone t⟩
    exact hnone _ ⟨j, (Finset.mem_filter.mp hj).2⟩

private abbrev Representatives (n : ℕ) := Fin n → ℝ≥0 → Fin n

private def trace (x : Paths n) (r : Representatives n) : Paths n := fun j t ↦ x (r j t) t

private noncomputable def attachRep (x : Paths n) (r : Representatives n) (i : Fin n) :
    Representatives n := fun j t ↦ r (if j = i then target (trace x r) i t else j) t

private noncomputable def reps (x : Paths n) (k : ℕ) : Representatives n :=
  ((List.finRange n).take k).foldl (attachRep x) (fun j _ ↦ j)

private lemma trace_reps (x : Paths n) (k : ℕ) :
    trace x (reps x k) = ((List.finRange n).take k).foldl attachPath x := by
  unfold reps
  suffices ∀ (l : List (Fin n)) r,
      trace x (l.foldl (attachRep x) r) = l.foldl attachPath (trace x r) from this _ _
  intro l
  induction l with
  | nil => intro r; rfl
  | cons i l ih =>
    intro r
    simp only [List.foldl_cons, ih]
    congr 1
    funext j t
    exact (attachPath_target (trace x r) i j t).symm

private lemma reps_succ (x : Paths n) {k : ℕ} (hk : k < n) :
    reps x (k + 1) = attachRep x (reps x k) ⟨k, hk⟩ := by
  have hl : k < (List.finRange n).length := by simpa using hk
  unfold reps
  rw [List.take_succ_eq_append_getElem hl, List.foldl_append, List.getElem_finRange]
  rfl

private structure ValidReps (x : Paths n) (r : Representatives n) (k : ℕ) : Prop where
  continuous : ∀ j, Continuous (trace x r j)
  below : ∀ j t, r j t ≤ j
  antitone : ∀ j, Antitone (r j)
  unprocessed : ∀ j : Fin n, k ≤ j.val → ∀ t, r j t = j
  initial : ∀ j, r j 0 = j
  persistent : ∀ i j : Fin n, i.val < k → j.val < k → ∀ {s t}, s ≤ t →
    trace x r i s = trace x r j s → r i t = r j t

private lemma validReps_succ {x : Paths n} {r : Representatives n} {k : ℕ}
    (hr : ValidReps x r k) (hk : k < n) (hstart : StrictMono fun j ↦ x j 0) :
    ValidReps x (attachRep x r ⟨k, hk⟩) (k + 1) := by
  classical
  let i : Fin n := ⟨k, hk⟩
  let y := trace x r
  let r' := attachRep x r i
  have hother {j : Fin n} (hji : j ≠ i) (t : ℝ≥0) : r' j t = r j t := by
    simp [r', attachRep, hji]
  have hi (t : ℝ≥0) : r i t = i := hr.unprocessed i le_rfl t
  have hbefore {t : ℝ≥0} (ht : target y i t = i) : r' i t = i := by
    simp [r', attachRep, y, ht, hi]
  have h0 : 0 ∉ contact y i := by
    rintro ⟨j, hj, he⟩
    apply (hstart hj).ne
    simpa [y, trace, hr.initial] using he.symm
  have hcont (j : Fin n) (hji : j ≠ i) : Continuous (trace x r' j) := by
    have heq : trace x r' j = trace x r j := funext fun t ↦ by simp [trace, hother hji]
    rw [heq]
    exact hr.continuous j
  have hpersist (hcase : ∀ s t, s ≤ t → ∀ j : Fin n, j < i →
      trace x r' i s = trace x r' j s → r' i t = r' j t) :
      ∀ a b : Fin n, a.val < k + 1 → b.val < k + 1 → ∀ {s t}, s ≤ t →
        trace x r' a s = trace x r' b s → r' a t = r' b t := by
    intro a b ha hb s t hst he
    by_cases hai : a = i
    · subst a
      change b.val < k + 1 at hb
      by_cases hbi : b = i
      · simp [hbi]
      · have hlt : b < i := by
          have hne := Fin.val_ne_of_ne hbi
          change b.val ≠ k at hne
          change b.val < k
          omega
        exact hcase s t hst b hlt he
    · by_cases hbi : b = i
      · subst b
        have hlt : a < i := by
          have hne := Fin.val_ne_of_ne hai
          change a.val ≠ k at hne
          change a.val < k
          omega
        exact (hcase s t hst a hlt he.symm).symm
      · simp only [trace, hother hai, hother hbi] at he ⊢
        apply hr.persistent a b _ _ hst he
        · have := Fin.val_ne_of_ne hai; change a.val ≠ k at this; omega
        · have := Fin.val_ne_of_ne hbi; change b.val ≠ k at this; omega
  have hunprocessed (j : Fin n) (hj : k + 1 ≤ j.val) (t : ℝ≥0) : r' j t = j := by
    have hji : j ≠ i := fun h ↦ by subst j; change k + 1 ≤ k at hj; omega
    rw [hother hji, hr.unprocessed j (by omega)]
  change ValidReps x r' (k + 1)
  rcases target_cases hr.continuous i with hnone | ⟨τ, j, hτ, hj, he, htarget⟩
  · have heq : r' = r := by
      funext a t
      by_cases ha : a = i
      · subst a
        exact (hbefore (hnone t).1).trans (hi t).symm
      · exact hother ha t
    refine ⟨heq ▸ hr.continuous, heq ▸ hr.below, heq ▸ hr.antitone, hunprocessed,
      heq ▸ hr.initial, hpersist ?_⟩
    intro s t hst a ha h
    exact ((hnone s).2 ⟨a, ha, by simpa [heq] using h⟩).elim
  · have hrep (t : ℝ≥0) : r' i t = if τ ≤ t then r j t else i := by
      change r (if i = i then target y i t else i) t = _
      rw [ite_eq_left rfl, htarget]
      split_ifs
      · rfl
      · exact hi t
    have hvalue (t : ℝ≥0) : trace x r' i t = if τ ≤ t then y j t else y i t := by
      simp only [trace, hrep]
      split_ifs <;> simp [y, trace, hi]
    have hτ0 : ¬τ ≤ 0 := fun h ↦ h0 ((le_antisymm h bot_le) ▸ hτ.1)
    refine ⟨?_, ?_, ?_, hunprocessed, ?_, hpersist ?_⟩
    · intro a
      by_cases ha : a = i
      · subst a
        have hfront : frontier (Ici τ) = {τ} := frontier_Ici' ⟨0, lt_of_not_ge hτ0⟩
        have hh : Continuous ((Ici τ).piecewise (y j) (y i)) := Continuous.piecewise
          (fun s hs ↦ by rw [hfront, mem_singleton_iff] at hs; subst s; exact he.symm)
          (hr.continuous j) (hr.continuous i)
        have hv : trace x r' i = (Ici τ).piecewise (y j) (y i) := funext hvalue
        exact hv.symm ▸ hh
      · exact hcont a ha
    · intro a t
      by_cases ha : a = i
      · subst a
        rw [hrep]
        split_ifs
        · exact (hr.below j t).trans hj.le
        · exact le_rfl
      · rw [hother ha]
        exact hr.below a t
    · intro a s t hst
      change r' a t ≤ r' a s
      by_cases ha : a = i
      · subst a
        simp only [hrep]
        by_cases hs : τ ≤ s
        · simp [hs, hs.trans hst, hr.antitone j hst]
        · by_cases ht : τ ≤ t
          · simpa [hs, ht] using (hr.below j t).trans hj.le
          · simp [hs, ht]
      · simpa only [hother ha] using hr.antitone a hst
    · intro a
      by_cases ha : a = i
      · subst a; simp [hrep, hτ0]
      · rw [hother ha, hr.initial]
    · intro s t hst a ha h
      have han : a ≠ i := ne_of_lt ha
      have hs : τ ≤ s := by
        by_contra hns
        rw [hvalue, ite_eq_right hns] at h
        exact hns (hτ.2 ⟨a, ha, by simpa only [trace, hother han, y] using h⟩)
      rw [hother han, hrep, ite_eq_left (hs.trans hst)]
      apply hr.persistent j a hj ha hst
      rw [hvalue, ite_eq_left hs] at h
      simpa only [trace, hother han, y] using h

private lemma validReps {x : Paths n} (hc : ∀ j, Continuous (x j))
    (hstart : StrictMono fun j ↦ x j 0) {k : ℕ} (hk : k ≤ n) :
    ValidReps x (reps x k) k := by
  induction k with
  | zero =>
    exact ⟨hc, fun _ _ ↦ le_rfl, fun _ _ _ _ ↦ le_rfl, fun _ _ _ ↦ rfl,
      fun _ ↦ rfl, fun _ _ h ↦ (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    rw [reps_succ x (by omega)]
    exact validReps_succ (ih (by omega)) (by omega) hstart

private lemma trace_reps_full (x : Paths n) : trace x (reps x n) = coalesce x := by
  rw [trace_reps, List.take_of_length_le (by simp), coalesce]

private lemma coalesced_order {x : Paths n} {r : Representatives n}
    (hr : ValidReps x r n) (hstart : StrictMono fun j ↦ x j 0) {i j : Fin n} (hij : i < j)
    (t : ℝ≥0) : trace x r i t ≤ trace x r j t := by
  by_contra! ht
  have h0 : trace x r i 0 < trace x r j 0 := by simpa [trace, hr.initial] using hstart hij
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc (show 0 ≤ t from zero_le)
    ((hr.continuous i).sub (hr.continuous j)).continuousOn
    (show (0 : ℝ) ∈ Icc (trace x r i 0 - trace x r j 0)
      (trace x r i t - trace x r j t) from ⟨sub_nonpos.mpr h0.le, sub_nonneg.mpr ht.le⟩)
  have hr' := hr.persistent i j i.isLt j.isLt hs.2 (sub_eq_zero.mp he)
  exact ht.ne (by simp [trace, hr'])

private lemma measurable_contact_pair {Ω : Type*} [MeasurableSpace Ω]
    {f g : ℝ≥0 → Ω → ℝ} (u : ℝ≥0) (hf : ∀ s ≤ u, Measurable (f s))
    (hg : ∀ s ≤ u, Measurable (g s)) (hc : ∀ ω, Continuous fun s ↦ f s ω - g s ω) :
    MeasurableSet {ω | ∃ s ≤ u, f s ω = g s ω} := by
  let K := Icc (0 : ℝ≥0) u
  have : Nonempty K := ⟨⟨0, le_rfl, zero_le⟩⟩
  let d := TopologicalSpace.denseSeq K
  have hd := TopologicalSpace.denseRange_denseSeq K
  have key (ω : Ω) : (∃ s ≤ u, f s ω = g s ω) ↔
      ∀ j : ℕ, ∃ k : ℕ, dist 0 (f (d k) ω - g (d k) ω) < 1 / ((j : ℝ) + 1) := by
    let h : K → ℝ := fun s ↦ f s ω - g s ω
    have hcont : Continuous h := (hc ω).comp continuous_subtype_val
    have hr : (∃ s ≤ u, f s ω = g s ω) ↔ 0 ∈ range h :=
      ⟨fun ⟨s, hs, he⟩ ↦ ⟨⟨s, zero_le, hs⟩, sub_eq_zero.mpr he⟩,
        fun ⟨s, he⟩ ↦ ⟨s, s.2.2, sub_eq_zero.mp he⟩⟩
    rw [hr, ← Metric.mem_closure_range_iff_nat]
    change 0 ∈ range h ↔ 0 ∈ closure (range (h ∘ d))
    rw [range_comp]
    exact ⟨fun hm ↦ hcont.range_subset_closure_image_dense hd hm,
      fun hm ↦ closure_minimal (image_subset_range _ _) (isCompact_range hcont).isClosed hm⟩
  have hset : {ω | ∃ s ≤ u, f s ω = g s ω} =
      {ω | ∀ j : ℕ, ∃ k : ℕ, dist 0 (f (d k) ω - g (d k) ω) < 1 / ((j : ℝ) + 1)} :=
    Set.ext key
  simp_rw [hset, ofPred_forall, ofPred_exists]
  exact .iInter fun j ↦ .iUnion fun k ↦
    measurableSet_lt (measurable_const.dist ((hf _ (d k).2.2).sub (hg _ (d k).2.2)))
      measurable_const

private noncomputable def cappedContact (x : Paths n) (i : Fin n) (t : ℝ≥0) : ℝ≥0 := by
  classical
  exact if (contact x i).Nonempty then min t (sInf (contact x i)) else t

private lemma cappedContact_le (x : Paths n) (i : Fin n) (t : ℝ≥0) :
    cappedContact x i t ≤ t := by
  unfold cappedContact
  split_ifs <;> simp

private lemma measurable_cappedContact {Ω : Type*} [MeasurableSpace Ω] {x : Ω → Paths n}
    (hc : ∀ ω j, Continuous (x ω j)) (i : Fin n) (t : ℝ≥0)
    (hm : ∀ j s, s ≤ t → Measurable (fun ω ↦ x ω j s)) :
    Measurable (fun ω ↦ cappedContact (x ω) i t) := by
  refine measurable_of_Iic fun u ↦ ?_
  by_cases hu : t ≤ u
  · rw [show (fun ω ↦ cappedContact (x ω) i t) ⁻¹' Iic u = univ from
      eq_univ_of_forall fun ω ↦ (cappedContact_le _ _ _).trans hu]
    exact MeasurableSet.univ
  · have hut : u ≤ t := le_of_not_ge hu
    have hset : (fun ω ↦ cappedContact (x ω) i t) ⁻¹' Iic u =
        ⋃ j : Fin n, ⋃ _ : j < i, {ω | ∃ s ≤ u, x ω i s = x ω j s} := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_iUnion, mem_ofPred_eq, cappedContact]
      by_cases h : (contact (x ω) i).Nonempty
      · simp only [h, ite_true, min_le_iff, hu, false_or]
        have hl := least_contact (hc ω) h
        constructor
        · intro hs
          obtain ⟨j, hj, he⟩ := hl.1
          exact ⟨j, hj, _, hs, he⟩
        · rintro ⟨j, hj, s, hs, he⟩
          exact (hl.2 ⟨j, hj, he⟩).trans hs
      · simp only [h, ite_false, hu, false_iff]
        rintro ⟨j, hj, s, _, he⟩
        exact h ⟨s, j, hj, he⟩
    rw [hset]
    exact .iUnion fun j ↦ .iUnion fun _ ↦ measurable_contact_pair u
      (fun s hs ↦ hm i s (hs.trans hut)) (fun s hs ↦ hm j s (hs.trans hut))
      (fun ω ↦ (hc ω i).sub (hc ω j))

private lemma target_eq_min {x : Paths n} (hc : ∀ j, Continuous (x j)) (i : Fin n) (t : ℝ≥0) :
    IsLeast {j | j = i ∨ j < i ∧ x i (cappedContact x i t) = x j (cappedContact x i t)}
      (target x i t) := by
  classical
  by_cases h : (contact x i).Nonempty
  · have hl := least_contact hc h
    by_cases ht : sInf (contact x i) ≤ t
    · let H := Finset.univ.filter fun j ↦
        j < i ∧ x i (sInf (contact x i)) = x j (sInf (contact x i))
      have hH : H.Nonempty := by
        obtain ⟨j, hj, he⟩ := hl.1
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, he⟩⟩
      have he : target x i t = H.min' hH := by
        change (if h : H.Nonempty then if sInf (contact x i) ≤ t then H.min' h else i
          else i) = _
        rw [dite_eq_left hH, ite_eq_left ht]
      have hmin := (Finset.mem_filter.mp (H.min'_mem hH)).2
      rw [he]
      simp only [cappedContact, h, ite_true, min_eq_right ht]
      exact ⟨Or.inr hmin, fun j hj ↦ hj.elim (fun hj ↦ hj ▸ hmin.1.le)
        (fun hj ↦ H.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))⟩
    · have ht' : ¬ ∃ j < i, x i t = x j t := fun he ↦ ht (hl.2 he)
      simp [target, ht, cappedContact, h, min_eq_left (le_of_not_ge ht), IsLeast,
        show ∀ j, ¬ (j < i ∧ x i t = x j t) from fun j hj ↦ ht' ⟨j, hj⟩]
  · have hnone (s : ℝ≥0) : ∀ j, ¬ (j < i ∧ x i s = x j s) :=
      fun j hj ↦ h ⟨s, j, hj⟩
    simp [target, cappedContact, h, hnone, IsLeast]

private lemma measurable_target {Ω : Type*} [MeasurableSpace Ω] {x : Ω → Paths n}
    (hc : ∀ ω j, Continuous (x ω j)) (i : Fin n) (t : ℝ≥0)
    (hm : ∀ j s, s ≤ t → Measurable (fun ω ↦ x ω j s)) :
    Measurable (fun ω ↦ target (x ω) i t) := by
  let σ (ω : Ω) : Iic t := ⟨cappedContact (x ω) i t, cappedContact_le _ _ _⟩
  have hσ : Measurable σ := (measurable_cappedContact hc i t hm).subtype_mk
  have hval (j : Fin n) : Measurable (fun ω ↦ x ω j (σ ω)) := by
    have h := measurable_uncurry_of_continuous_of_measurable
      (fun ω ↦ (hc ω j).comp (continuous_subtype_val (p := (· ∈ Iic t))))
      (fun s ↦ hm j s s.2)
    exact h.comp (hσ.prodMk measurable_id)
  let C (j : Fin n) : Set Ω := {ω | j = i ∨ j < i ∧ x ω i (σ ω) = x ω j (σ ω)}
  have hC (j : Fin n) : MeasurableSet (C j) :=
    (MeasurableSet.const _).union
      ((MeasurableSet.const _).inter (measurableSet_eq_fun (hval i) (hval j)))
  refine measurable_to_countable' fun j ↦ ?_
  have he : {ω | target (x ω) i t = j} = C j ∩ ⋂ l : Fin n, ⋂ _ : l < j, (C l)ᶜ := by
    ext ω
    have hl := target_eq_min (hc ω) i t
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff]
    constructor
    · rintro rfl
      exact ⟨hl.1, fun l hlt hc ↦ hlt.not_ge (hl.2 hc)⟩
    · rintro ⟨hc, hlt⟩
      exact le_antisymm (hl.2 hc) (le_of_not_gt (fun h ↦ hlt _ h hl.1))
  change MeasurableSet {ω | target (x ω) i t = j}
  rw [he]
  exact (hC j).inter (.iInter fun l ↦ .iInter fun _ ↦ (hC l).compl)

private lemma measurable_select {Ω ι E : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]
    [MeasurableSpace E] [Countable ι] [MeasurableSingletonClass ι] {s : Ω → ι}
    {f : ι → Ω → E} (hs : Measurable s) (hf : ∀ j, Measurable (f j)) :
    Measurable (fun ω ↦ f (s ω) ω) :=
  (measurable_from_prod_countable_right (f := fun p : ι × Ω ↦ f p.1 p.2) hf).comp
    (hs.prodMk measurable_id)

private lemma measurable_reps {Ω : Type*} [MeasurableSpace Ω] {x : Ω → Paths n}
    (hc : ∀ ω j, Continuous (x ω j)) (hstart : ∀ ω, StrictMono fun j ↦ x ω j 0)
    {k : ℕ} (hk : k ≤ n) {u : ℝ≥0} (hm : ∀ j s, s ≤ u → Measurable (fun ω ↦ x ω j s)) :
    ∀ j s, s ≤ u → Measurable fun ω ↦ reps (x ω) k j s := by
  induction k with
  | zero => exact fun _ _ _ ↦ measurable_const
  | succ k ih =>
    let i : Fin n := ⟨k, by omega⟩
    have hr := ih (by omega)
    have hval (j : Fin n) (s : ℝ≥0) (hs : s ≤ u) :
        Measurable (fun ω ↦ trace (x ω) (reps (x ω) k) j s) :=
      measurable_select (hr j s hs) (fun l ↦ hm l s hs)
    intro j s hs
    simp only [reps_succ _ (show k < n from i.isLt), attachRep]
    change Measurable (fun ω ↦ reps (x ω) k
      (if j = i then target (trace (x ω) (reps (x ω) k)) i s else j) s)
    by_cases he : j = i
    · simp only [ite_eq_left he]
      exact measurable_select (measurable_target
        (fun ω ↦ (validReps (hc ω) (hstart ω) (Nat.le_of_lt i.isLt)).continuous) i s
        (fun l v hv ↦ hval l v (hv.trans hs))) (fun l ↦ hr l s hs)
    · simpa only [ite_eq_right he] using hr j s hs

private noncomputable def mesh (t : ℝ≥0) (k j : ℕ) : ℝ≥0 :=
  (j : ℝ≥0) * (t / ((k : ℝ≥0) + 1))

private lemma mesh_mono (t : ℝ≥0) (k : ℕ) : Monotone (mesh t k) :=
  fun _ _ h ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) zero_le

private lemma mesh_end (t : ℝ≥0) (k : ℕ) : mesh t k (k + 1) = t := by
  simp [mesh, field]

private def increment (x : Paths n) (j : Fin n) (u v : ℝ≥0) : ℝ :=
  x j v - x j u

-- Only intervals on which the representative changes contribute an error to the sum.
private lemma tendsto_sum_increments {x : Paths n} (hx : ∀ j, Continuous (x j))
    {r : ℝ≥0 → Fin n} (hr : Antitone r) (hy : Continuous fun s ↦ x (r s) s) (t : ℝ≥0) :
    Tendsto (fun k : ℕ ↦ ∑ l ∈ Finset.range (k + 1),
      increment x (r (mesh t k l)) (mesh t k l) (mesh t k (l + 1))) atTop
      (𝓝 (x (r t) t - x (r 0) 0)) := by
  let y (s : ℝ≥0) := x (r s) s
  change Tendsto _ atTop (𝓝 (y t - y 0))
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  let e := ε / (2 * ((n : ℝ) + 1))
  have he : 0 < e := by dsimp [e]; positivity
  let f (s : ℝ≥0) := ((fun j : Fin n ↦ x j s), y s)
  have hf : Continuous f := (continuous_pi fun j ↦ hx j).prodMk hy
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hf.continuousOn (s := Icc (0 : ℝ≥0) t))) e he
  have hstep : Tendsto (fun k : ℕ ↦ (t : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t : ℝ)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hstep.eventually_lt_const hδ)
  refine ⟨N, fun k hk ↦ ?_⟩
  let u := mesh t k
  have hu (l : ℕ) (hl : l ≤ k + 1) : u l ∈ Icc (0 : ℝ≥0) t :=
    ⟨zero_le, (mesh_mono t k hl).trans (mesh_end t k).le⟩
  have herror (l : ℕ) (hl : l ∈ Finset.range (k + 1)) :
      ‖increment x (r (u l)) (u l) (u (l + 1)) - (y (u (l + 1)) - y (u l))‖ ≤
        2 * e * ((r (u l)).val - ((r (u (l + 1))).val : ℝ)) := by
    have hu' : u l ≤ u (l + 1) := mesh_mono _ _ l.le_succ
    have hd : dist (u (l + 1)) (u l) < δ := by
      change dist ((u (l + 1) : ℝ≥0) : ℝ) (u l : ℝ) < δ
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hu'))]
      convert hN k hk using 1
      simp only [u, mesh, Nat.cast_add, Nat.cast_one, NNReal.coe_mul, NNReal.coe_div,
        NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]
      ring
    have hc := hclose (u (l + 1)) (hu (l + 1) (Finset.mem_range.mp hl))
      (u l) (hu l (Finset.mem_range.mp hl).le) hd
    rw [Prod.dist_eq] at hc
    have hxclose : dist (x (r (u l)) (u (l + 1))) (x (r (u l)) (u l)) < e :=
      lt_of_le_of_lt ((dist_le_pi_dist (f (u (l + 1))).1 (f (u l)).1
        (r (u l))).trans (le_max_left _ _)) hc
    have hyclose : dist (y (u (l + 1))) (y (u l)) < e :=
      lt_of_le_of_lt (le_max_right _ _) hc
    rw [Real.dist_eq] at hxclose hyclose
    by_cases h : r (u (l + 1)) = r (u l)
    · simp [increment, y, h]
    · have hlt : (r (u (l + 1))).val < (r (u l)).val := lt_of_le_of_ne (hr hu') (Fin.val_ne_of_ne h)
      have hle : 1 ≤ ((r (u l)).val : ℝ) - (r (u (l + 1))).val := by
        have hh : (r (u (l + 1))).val + 1 ≤ (r (u l)).val := by omega
        exact le_sub_iff_add_le.mpr (by exact_mod_cast (Nat.add_comm 1 _ ▸ hh))
      calc
        _ ≤ ‖increment x (r (u l)) (u l) (u (l + 1))‖ +
              ‖y (u (l + 1)) - y (u l)‖ := norm_sub_le _ _
        _ ≤ 2 * e := by rw [Real.norm_eq_abs, Real.norm_eq_abs, increment]; linarith
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hle
  have htel : (∑ l ∈ Finset.range (k + 1), (y (u (l + 1)) - y (u l))) = y t - y 0 := by
    change (∑ l ∈ Finset.range (k + 1), ((y ∘ u) (l + 1) - (y ∘ u) l)) = _
    rw [Finset.sum_range_sub]
    simp [u, mesh_end, show mesh t k 0 = 0 by simp [mesh]]
  rw [dist_eq_norm, ← htel, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans_lt ((Finset.sum_le_sum herror).trans_lt ?_)
  rw [← Finset.mul_sum, Finset.sum_range_sub' (fun l ↦ ((r (u l)).val : ℝ))]
  have hrn : ((r (u 0)).val : ℝ) ≤ n := by exact_mod_cast (r (u 0)).isLt.le
  have hnn : 0 ≤ ((r (u (k + 1))).val : ℝ) := Nat.cast_nonneg _
  calc
    _ ≤ 2 * e * n := by gcongr; linarith
    _ < 2 * e * ((n : ℝ) + 1) := by gcongr; linarith
    _ = ε := by dsimp [e]; field_simp

private lemma occupation_le_of_joined {x : Paths n} {r : Representatives n}
    (hr : ValidReps x r n) {a b : Fin n} {A : Finset (Fin n)} (ha : a ∈ A)
    (hb : b ∉ A) {t : ℝ≥0} (he : trace x r a t = trace x r b t) :
    occupation (trace x r) A ≤ ENNReal.ofReal t := by
  rw [occupation, ← sub_zero (t : ℝ), ← Real.volume_Icc]
  apply measure_mono
  rintro u ⟨hu, v, _, hv⟩
  refine ⟨hu, le_of_not_gt fun htu ↦ hb ?_⟩
  have ht : t ≤ u.toNNReal := by
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ hu]
    exact htu.le
  have hab := hr.persistent a b a.isLt b.isLt ht he
  rw [← hv b]
  exact (show trace x r b u.toNNReal = trace x r a u.toNNReal by simp [trace, hab]).trans
    ((hv a).mpr ha)

private lemma indepFun_pi_columns {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace B] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → A} {Y : Fin n → Ω → B}
    (hX : ∀ j, Measurable (X j)) (hY : ∀ j, Measurable (Y j))
    (hpair : iIndepFun (fun j ω ↦ (X j ω, Y j ω)) P) (hrow : ∀ j, IndepFun (X j) (Y j) P) :
    IndepFun (fun ω j ↦ X j ω) (fun ω j ↦ Y j ω) P := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow A B (Fin n)
  have hXm := Measurable.of_eval hX
  have hYm := Measurable.of_eval hY
  have hXYm := Measurable.of_eval (fun j ↦ (hX j).prodMk (hY j))
  have hx := (hpair.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)).map_fun_eq_pi_map
    (fun j ↦ (hX j).aemeasurable)
  have hy := (hpair.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)).map_fun_eq_pi_map
    (fun j ↦ (hY j).aemeasurable)
  refine (indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable hYm.aemeasurable).2 ?_
  change P.map (e ∘ (fun ω j ↦ (X j ω, Y j ω))) = _
  rw [← Measure.map_map e.measurable hXYm, hpair.map_fun_eq_pi_map
    (fun j ↦ ((hX j).prodMk (hY j)).aemeasurable)]
  simp_rw [fun j ↦ (hrow j).map_prod_eq_prod_map_map (hX j).aemeasurable (hY j).aemeasurable]
  rw [hx, hy]
  exact (measurePreserving_arrowProdEquivProdArrow A B (Fin n)
    (fun j ↦ P.map (X j)) (fun j ↦ P.map (Y j))).map_eq

private abbrev Noise (n : ℕ) (Ω : Type*) := Fin n → ℝ≥0 → Ω → ℝ

private def pastValues {Ω : Type*} (B : Noise n Ω) (s : ℝ≥0) (ω : Ω) (j : Fin n)
    (u : Iic s) : ℝ := B j u ω

private abbrev past {Ω : Type*} (B : Noise n Ω) (s : ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.comap (pastValues B s) inferInstance

private lemma past_eval {Ω : Type*} (B : Noise n Ω) {s u : ℝ≥0} (h : u ≤ s) (j : Fin n) :
    @Measurable Ω ℝ (past B s) _ (B j u) :=
  show @Measurable Ω ℝ (past B s) _ (fun ω ↦ pastValues B s ω j ⟨u, h⟩) from
    (measurable_pi_apply (⟨u, h⟩ : Iic s)).comp
      ((measurable_pi_apply j).comp (comap_measurable (pastValues B s)))

private lemma past_mono {Ω : Type*} (B : Noise n Ω) : Monotone (past B) := by
  intro s u hsu
  let : MeasurableSpace Ω := past B u
  exact (Measurable.of_eval (fun j ↦ Measurable.of_eval
    (fun (v : Iic s) ↦ past_eval B (v.2.trans hsu) j))).comap_le

private lemma past_le {Ω : Type*} [MeasurableSpace Ω] {B : Noise n Ω}
    (hm : ∀ j t, Measurable (B j t)) (s : ℝ≥0) : past B s ≤ ‹MeasurableSpace Ω› :=
  (Measurable.of_eval fun j ↦ Measurable.of_eval fun v : Iic s ↦ hm j v).comap_le

private def delta {Ω : Type*} (B : Noise n Ω) (s t : ℝ≥0) (j : Fin n) (ω : Ω) : ℝ :=
  B j t ω - B j s ω

private lemma indep_past_delta {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : Noise n Ω} (hm : ∀ j t, Measurable (B j t))
    (hB : ∀ j, IsPreBrownianReal (B j) P) (hi : iIndepFun (fun j ω t ↦ B j t ω) P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    IndepFun (pastValues B s) (fun ω j ↦ delta B s t j ω) P := by
  apply indepFun_pi_columns
  · exact fun j ↦ Measurable.of_eval fun u ↦ hm j u
  · exact fun j ↦ (hm j t).sub (hm j s)
  · exact hi.comp (fun _ f ↦ ((fun u : Iic s ↦ f u), f t - f s)) (fun _ ↦
      (Measurable.of_eval fun _ ↦ measurable_pi_apply _).prodMk
        ((measurable_pi_apply t).sub (measurable_pi_apply s)))
  · intro j
    have h := ((hB j).indepFun_shift s).symm.comp measurable_id (measurable_pi_apply (t - s))
    change IndepFun (fun ω (u : Iic s) ↦ B j u ω) (fun ω ↦ B j t ω - B j s ω) P
    simpa only [Function.comp_def, add_tsub_cancel_of_le hst, id_eq] using h

private abbrev DistinctPair (n : ℕ) := {p : Fin n × Fin n // p.1 ≠ p.2}

private def gapIncrement {Ω : Type*} (B : Noise n Ω) (s t : ℝ≥0) (p : DistinctPair n)
    (ω : Ω) : ℝ := delta B s t p.1.1 ω - delta B s t p.1.2 ω

private lemma gapIncrement_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : Noise n Ω}
    (hB : ∀ j, IsPreBrownianReal (B j) P) (hi : iIndepFun (fun j ω t ↦ B j t ω) P)
    {s t : ℝ≥0} (hst : s ≤ t) (p : DistinctPair n) :
    HasLaw (gapIncrement B s t p) (gaussianReal 0 ((t - s) + (t - s))) P := by
  have hd (j : Fin n) : HasLaw (delta B s t j) (gaussianReal 0 (t - s)) P := by
    have hdist : nndist (t : ℝ) (s : ℝ) = t - s := by
      apply NNReal.eq
      rw [coe_nndist, Real.dist_eq, NNReal.coe_sub hst,
        abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))]
    rw [← hdist]
    exact (hB j).hasLaw_sub t s
  have hneg : HasLaw (fun ω ↦ -(delta B s t p.1.2 ω)) (gaussianReal 0 (t - s)) P := by
    simpa using gaussianReal_const_mul (hd p.1.2) (-1)
  have hind := (hi.indepFun p.2).comp
    ((measurable_pi_apply t).sub (measurable_pi_apply s))
    (((measurable_pi_apply t).sub (measurable_pi_apply s)).neg)
  refine ⟨(hd p.1.1).aemeasurable.sub (hd p.1.2).aemeasurable, ?_⟩
  have hl := gaussianReal_add_gaussianReal_of_indepFun hind (hd p.1.1) hneg
  rw [zero_add] at hl
  convert hl using 2
  funext ω
  exact sub_eq_add_neg _ _

private lemma select_indep_law {Ω ι : Type*} [m : MeasurableSpace Ω] [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : MeasurableSpace Ω} (hσ : σ ≤ m) {c : Ω → ι} (hc : @Measurable Ω ι σ _ c)
    {Y : ι → Ω → ℝ} {ν : Measure ℝ} (hY : ∀ i, @Measurable Ω ℝ m _ (Y i))
    (hi : ∀ i, Indep σ (MeasurableSpace.comap (Y i) inferInstance) P)
    (hlaw : ∀ i, HasLaw (Y i) ν P) {F : Ω → ℝ} (hF : @Measurable Ω ℝ σ _ F) :
    IndepFun F (fun ω ↦ Y (c ω) ω) P ∧ HasLaw (fun ω ↦ Y (c ω) ω) ν P := by
  let Z (ω : Ω) := Y (c ω) ω
  have hm : @Measurable Ω ℝ m _ Z := @measurable_select Ω ι ℝ m _ _ _ _ c Y
    (hc.mono hσ le_rfl) hY
  have mass (E : Set Ω) (hE : MeasurableSet[σ] E) (T : Set ℝ) (hT : MeasurableSet T) :
      P (E ∩ Z ⁻¹' T) = P E * ν T := by
    let C (i : ι) := E ∩ c ⁻¹' {i}
    have hCm (i : ι) : MeasurableSet[σ] (C i) :=
      hE.inter (hc (measurableSet_singleton i))
    have hC : (⋃ i, C i) = E := by ext ω; simp [C]
    have hdis : Pairwise (Disjoint on C) := by
      intro i j hij
      exact Set.disjoint_left.2 fun ω hwi hwj ↦ hij (hwi.2.symm.trans hwj.2)
    have hZ : E ∩ Z ⁻¹' T = ⋃ i, C i ∩ Y i ⁻¹' T := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_iUnion, C, mem_singleton_iff, Z]
      exact ⟨fun h ↦ ⟨c ω, ⟨h.1, rfl⟩, h.2⟩, fun ⟨i, ⟨hE, hi⟩, hT⟩ ↦
        ⟨hE, hi.symm ▸ hT⟩⟩
    rw [hZ, measure_iUnion (fun i j hij ↦ (hdis hij).mono inter_subset_left inter_subset_left)
      (fun i ↦ (hσ _ (hCm i)).inter (hY i hT)), ← hC,
      measure_iUnion hdis (fun i ↦ hσ _ (hCm i)), ← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro i
    rw [(Indep_iff _ _ _).mp (hi i) _ _ (hCm i) (comap_measurable _ hT),
      ← Measure.map_apply (hY i) hT, (hlaw i).map_eq]
  have hZlaw : HasLaw Z ν P := by
    refine ⟨hm.aemeasurable, Measure.ext fun T hT ↦ ?_⟩
    rw [Measure.map_apply hm hT]
    simpa using mass univ MeasurableSet.univ T hT
  refine ⟨(indepFun_iff_measure_inter_preimage_eq_mul).2 (fun S T hS hT ↦ ?_), hZlaw⟩
  change P (F ⁻¹' S ∩ Z ⁻¹' T) = _
  rw [mass _ (hF hS) T hT, ← hZlaw.map_eq, Measure.map_apply hm hT]

private lemma predictable_gap_law {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Noise n Ω} (hm : ∀ j t, Measurable (B j t))
    (hB : ∀ j, IsPreBrownianReal (B j) P) (hi : iIndepFun (fun j ω t ↦ B j t ω) P)
    {s t : ℝ≥0} (hst : s ≤ t) {c : Ω → DistinctPair n} (hc : @Measurable Ω _ (past B s) _ c)
    {F : Ω → ℝ} (hF : @Measurable Ω ℝ (past B s) _ F) :
    IndepFun F (fun ω ↦ gapIncrement B s t (c ω) ω) P ∧
      HasLaw (fun ω ↦ gapIncrement B s t (c ω) ω) (gaussianReal 0 ((t - s) + (t - s))) P := by
  refine select_indep_law (past_le hm _) hc
    (fun p ↦ ((hm p.1.1 t).sub (hm p.1.1 s)).sub ((hm p.1.2 t).sub (hm p.1.2 s)))
    (fun p ↦ ?_) (gapIncrement_law hB hi hst) hF
  exact (indep_past_delta hm hB hi hst).comp measurable_id
    ((measurable_pi_apply p.1.1).sub (measurable_pi_apply p.1.2))

private noncomputable def meshValue {Ω : Type*} (B : Noise n Ω) (u : ℕ → ℝ≥0)
    (c : ℕ → Ω → DistinctPair n) (a : ℝ) (l : ℕ) (ω : Ω) : ℝ :=
  a + ∑ j ∈ Finset.range l, gapIncrement B (u j) (u (j + 1)) (c j ω) ω

private lemma meshValue_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : Noise n Ω} (hm : ∀ j t, Measurable (B j t))
    (hB : ∀ j, IsPreBrownianReal (B j) P) (hi : iIndepFun (fun j ω t ↦ B j t ω) P)
    {u : ℕ → ℝ≥0} (hu : Monotone u) (hu0 : u 0 = 0) {c : ℕ → Ω → DistinctPair n}
    (hc : ∀ j, @Measurable Ω _ (past B (u j)) _ (c j)) (a : ℝ) (l : ℕ) :
    HasLaw (meshValue B u c a l) (gaussianReal a (u l + u l)) P := by
  have hval (l : ℕ) : @Measurable Ω ℝ (past B (u l)) _ (meshValue B u c a l) := by
    let : MeasurableSpace Ω := past B (u l)
    apply measurable_const.add
    refine Finset.measurable_fun_sum _ (fun j hj ↦ ?_)
    have h1 : u (j + 1) ≤ u l := hu (Finset.mem_range.mp hj)
    have h2 : u j ≤ u l := (hu j.le_succ).trans h1
    exact measurable_select ((hc j).mono (past_mono B h2) le_rfl) (fun p ↦
      ((past_eval B h1 p.1.1).sub (past_eval B h2 p.1.1)).sub
        ((past_eval B h1 p.1.2).sub (past_eval B h2 p.1.2)))
  induction l with
  | zero =>
    refine ⟨(hval 0).mono (past_le hm _) le_rfl |>.aemeasurable, ?_⟩
    have he : meshValue B u c a 0 = fun _ ↦ a := by funext ω; simp [meshValue]
    rw [he, hu0, zero_add, gaussianReal_zero_var, Measure.map_const, measure_univ, one_smul]
  | succ l ih =>
    have hst := hu l.le_succ
    obtain ⟨hind, hlaw⟩ := predictable_gap_law hm hB hi hst (hc l) (hval l)
    have he : u l + u l + (u (l + 1) - u l + (u (l + 1) - u l)) =
        u (l + 1) + u (l + 1) := by
      rw [← add_add_add_comm, add_tsub_cancel_of_le hst]
    refine ⟨(hval (l + 1)).mono (past_le hm _) le_rfl |>.aemeasurable, ?_⟩
    have hl := gaussianReal_add_gaussianReal_of_indepFun hind ih hlaw
    rw [add_zero, he] at hl
    convert hl using 2
    funext ω
    simp only [meshValue, Pi.add_def, Finset.sum_range_succ, add_assoc]

private noncomputable def gridStart (n : ℕ) (j : Fin n) : ℝ := ((j.val : ℝ) + 1) / n

private noncomputable def shiftedPaths {Ω : Type*} (B : Noise n Ω) (ω : Ω) : Paths n :=
  fun j t ↦ gridStart n j + B j t ω

private lemma shifted_strictMono {Ω : Type*} {B : Noise n Ω}
    (h0 : ∀ j ω, B j 0 ω = 0) (ω : Ω) : StrictMono fun j ↦ shiftedPaths B ω j 0 := by
  intro i j hij
  simp only [shiftedPaths, h0, add_zero, gridStart]
  exact div_lt_div_of_pos_right (by exact_mod_cast Nat.add_lt_add_right hij 1)
    (by exact_mod_cast i.isLt.pos)

private noncomputable def reflectedPair {Ω : Type*} (B : Noise n Ω) (s : ℝ≥0)
    {i j : Fin n} (hij : i < j) (flip : Bool) (ω : Ω) : DistinctPair n :=
  let ri := reps (shiftedPaths B ω) n i s
  let rj := reps (shiftedPaths B ω) n j s
  if h : rj = ri then
    if flip then ⟨(i, j), hij.ne⟩ else ⟨(j, i), hij.ne'⟩
  else ⟨(rj, ri), h⟩

private lemma measurable_reflectedPair {Ω : Type*} {B : Noise n Ω}
    (hcont : ∀ j ω, Continuous fun s ↦ B j s ω) (h0 : ∀ j ω, B j 0 ω = 0)
    (s : ℝ≥0) {i j : Fin n} (hij : i < j) (flip : Bool) :
    @Measurable Ω _ (past B s) _ (reflectedPair B s hij flip) := by
  let : MeasurableSpace Ω := past B s
  have h (l : Fin n) : Measurable (fun ω ↦ reps (shiftedPaths B ω) n l s) :=
    measurable_reps (fun ω l ↦ continuous_const.add (hcont l ω)) (shifted_strictMono h0)
      le_rfl (fun l _ ht ↦ (past_eval B ht l).const_add _) l s le_rfl
  apply Measurable.subtype_mk
  change Measurable (fun ω ↦ ((reflectedPair B s hij flip ω : DistinctPair n) : Fin n × Fin n))
  have he : (fun ω ↦ ((reflectedPair B s hij flip ω : DistinctPair n) : Fin n × Fin n)) =
      fun ω ↦ if reps (shiftedPaths B ω) n j s = reps (shiftedPaths B ω) n i s then
        (if flip then (i, j) else (j, i)) else
        (reps (shiftedPaths B ω) n j s, reps (shiftedPaths B ω) n i s) := by
    funext ω
    by_cases he : reps (shiftedPaths B ω) n j s = reps (shiftedPaths B ω) n i s <;>
      cases flip <;> simp [reflectedPair, he]
  rw [he]
  exact measurable_const.ite (measurableSet_eq_fun (h j) (h i)) ((h j).prodMk (h i))

private def clip (x : ℝ) : ℝ := max (-1) (min 1 x)

private lemma clip_lipschitz : LipschitzWith 1 clip :=
  (LipschitzWith.id.const_min 1).const_max (-1)

private lemma clip_neg (x : ℝ) : clip (-x) = -clip x := by
  unfold clip
  simp only [max_def, min_def]
  split_ifs <;> linarith

private lemma clip_bound (x : ℝ) : ‖clip x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private noncomputable def realSign (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0

private lemma tendsto_clip (x : ℝ) :
    Tendsto (fun k : ℕ ↦ clip (((k : ℝ) + 1) * x)) atTop (𝓝 (realSign x)) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · obtain ⟨N, hN⟩ := exists_nat_gt ((-1 : ℝ) / x)
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun k hk ↦ ?_⟩)
    have hh : (-1 : ℝ) / x < (k : ℝ) + 1 := by
      have hkn : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
      linarith
    have hmul : ((k : ℝ) + 1) * x ≤ -1 := ((div_lt_iff_of_neg hx).mp hh).le
    have hm : ((k : ℝ) + 1) * x ≤ 1 := hmul.trans (by norm_num)
    simp [realSign, hx, hx.not_gt, clip, min_eq_right hm, max_eq_left hmul]
  · simp [clip, realSign]
  · obtain ⟨N, hN⟩ := exists_nat_gt ((1 : ℝ) / x)
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun k hk ↦ ?_⟩)
    have hh : (1 : ℝ) / x < (k : ℝ) + 1 := by
      have hkn : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
      linarith
    have hmul := ((div_lt_iff₀ hx).mp hh).le
    simp [realSign, hx, clip, min_eq_left hmul]

private lemma tendsto_integral_clip {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsFiniteMeasure μ]
    {V : E → ℝ} (hV : Measurable V) :
    Tendsto (fun k : ℕ ↦ ∫ ω, clip (((k : ℝ) + 1) * V ω) ∂μ) atTop
      (𝓝 (∫ ω, realSign (V ω) ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun k ↦ (clip_lipschitz.continuous.measurable.comp
      (hV.const_mul ((k : ℝ) + 1))).aestronglyMeasurable)
    (integrable_const _) (fun _ ↦ ae_of_all _ fun _ ↦ clip_bound _)
    (ae_of_all _ fun ω ↦ tendsto_clip (V ω))

-- The two sums use the same increments before coalescence and opposite increments after it.
-- They have the same Gaussian law, so odd test functions cancel the post-coalescence part.
private lemma gap_sign_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : Noise n Ω} (hm : ∀ j t, Measurable (B j t))
    (hB : ∀ j, IsPreBrownianReal (B j) P) (hi : iIndepFun (fun j ω t ↦ B j t ω) P)
    (hc : ∀ j ω, Continuous fun s ↦ B j s ω) (h0 : ∀ j ω, B j 0 ω = 0)
    {i j : Fin n} (hij : i < j) (t : ℝ≥0) :
    let x := shiftedPaths B
    let g (ω : Ω) := trace (x ω) (reps (x ω) n) j t - trace (x ω) (reps (x ω) n) i t
    let a := gridStart n j - gridStart n i
    (∫ ω, realSign (g ω) ∂P) = ∫ z, realSign z ∂gaussianReal a (t + t) := by
  intro x g a
  let r (ω : Ω) := reps (x ω) n
  have hxc (ω : Ω) (l : Fin n) : Continuous (x ω l) := continuous_const.add (hc l ω)
  have hv (ω : Ω) := validReps (hxc ω) (shifted_strictMono h0 ω) (le_refl n)
  let Y (flip : Bool) (k : ℕ) :=
    meshValue B (mesh t k) (fun l ↦ reflectedPair B (mesh t k l) hij flip) a (k + 1)
  have hY (flip : Bool) (k : ℕ) : HasLaw (Y flip k) (gaussianReal a (t + t)) P := by
    have law := meshValue_law hm hB hi (mesh_mono t k) (by simp [mesh])
      (fun l ↦ measurable_reflectedPair hc h0 (mesh t k l) hij flip) a (k + 1)
    rw [mesh_end] at law
    exact law
  let G (k : ℕ) (ω : Ω) : ℝ := a + ∑ l ∈ Finset.range (k + 1),
    (increment (x ω) (r ω j (mesh t k l)) (mesh t k l) (mesh t k (l + 1)) -
      increment (x ω) (r ω i (mesh t k l)) (mesh t k l) (mesh t k (l + 1)))
  have hG (ω : Ω) : Tendsto (fun k ↦ G k ω) atTop (𝓝 (g ω)) := by
    have h := (tendsto_sum_increments (hxc ω) ((hv ω).antitone j) ((hv ω).continuous j) t).sub
      (tendsto_sum_increments (hxc ω) ((hv ω).antitone i) ((hv ω).continuous i) t)
    have hh := h.const_add a
    simp only [G, Finset.sum_sub_distrib]
    convert hh using 2
    simp only [(hv ω).initial, g, trace]
    change _ = a + (x ω (r ω j t) t - x ω j 0 - (x ω (r ω i t) t - x ω i 0))
    simp only [a, x, shiftedPaths, h0, add_zero]
    ring
  have hsum (k : ℕ) (ω : Ω) : Y false k ω + Y true k ω = G k ω + G k ω := by
    let d (flip : Bool) (l : ℕ) :=
      gapIncrement B (mesh t k l) (mesh t k (l + 1)) (reflectedPair B (mesh t k l) hij flip ω) ω
    let e (l : ℕ) :=
      increment (x ω) (r ω j (mesh t k l)) (mesh t k l) (mesh t k (l + 1)) -
        increment (x ω) (r ω i (mesh t k l)) (mesh t k l) (mesh t k (l + 1))
    have h (l : ℕ) : d false l + d true l = e l + e l := by
      by_cases he : r ω j (mesh t k l) = r ω i (mesh t k l)
      · change reps (shiftedPaths B ω) n j (mesh t k l) =
          reps (shiftedPaths B ω) n i (mesh t k l) at he
        simp [d, e, reflectedPair, he, gapIncrement, x, r]
      · change reps (shiftedPaths B ω) n j (mesh t k l) ≠
          reps (shiftedPaths B ω) n i (mesh t k l) at he
        simp only [d, e, reflectedPair, dite_eq_right he, gapIncrement, increment, delta, x, r,
          shiftedPaths]
        ring
    have hs := Finset.sum_congr (s₁ := Finset.range (k + 1)) rfl (fun l _ ↦ h l)
    simp only [Finset.sum_add_distrib] at hs
    change (a + ∑ l ∈ Finset.range (k + 1), d false l) +
      (a + ∑ l ∈ Finset.range (k + 1), d true l) =
        (a + ∑ l ∈ Finset.range (k + 1), e l) + (a + ∑ l ∈ Finset.range (k + 1), e l)
    linarith
  have hsame (ω : Ω) (hg : g ω ≠ 0) (k : ℕ) : Y false k ω = Y true k ω := by
    unfold Y meshValue
    congr 1
    apply Finset.sum_congr rfl
    intro l hl
    have hlt : mesh t k l ≤ t :=
      (mesh_mono t k (Finset.mem_range.mp hl).le).trans (mesh_end t k).le
    have hne : r ω j (mesh t k l) ≠ r ω i (mesh t k l) := by
      intro he
      have heq : trace (x ω) (r ω) j (mesh t k l) = trace (x ω) (r ω) i (mesh t k l) :=
        congrArg (fun p ↦ x ω p (mesh t k l)) he
      have ht := (hv ω).persistent j i j.isLt i.isLt hlt heq
      exact hg (sub_eq_zero.mpr (congrArg (fun p ↦ x ω p t) ht))
    have hpair : reflectedPair B (mesh t k l) hij false ω =
        reflectedPair B (mesh t k l) hij true ω := by
      change reps (shiftedPaths B ω) n j (mesh t k l) ≠
        reps (shiftedPaths B ω) n i (mesh t k l) at hne
      simp only [reflectedPair, dite_eq_right hne]
    simp only [hpair]
  have hgm : Measurable g := by
    have hy (l : Fin n) : Measurable (fun ω ↦ trace (x ω) (r ω) l t) :=
      measurable_select (measurable_reps hxc (shifted_strictMono h0) le_rfl
        (fun l s _ ↦ (hm l s).const_add _) l t le_rfl) (fun l ↦ (hm l t).const_add _)
    exact (hy j).sub (hy i)
  have testInt (c : ℝ) :
      (∫ ω, clip (c * g ω) ∂P) = ∫ z, clip (c * z) ∂gaussianReal a (t + t) := by
    let f (z : ℝ) := clip (c * z)
    have hf : Continuous f := clip_lipschitz.continuous.comp (continuous_const.mul continuous_id)
    let H (k : ℕ) (ω : Ω) := f (Y false k ω) + f (Y true k ω)
    have hH (k : ℕ) : AEStronglyMeasurable (H k) P :=
      (hf.measurable.comp_aemeasurable (hY false k).aemeasurable).aestronglyMeasurable.add
        (hf.measurable.comp_aemeasurable (hY true k).aemeasurable).aestronglyMeasurable
    have hb (k : ℕ) (ω : Ω) : ‖H k ω‖ ≤ (2 : ℝ) := by
      change ‖f (Y false k ω) + f (Y true k ω)‖ ≤ 2
      exact (norm_add_le _ _).trans (by
        have h1 := clip_bound (c * Y false k ω)
        have h2 := clip_bound (c * Y true k ω)
        change ‖clip (c * Y false k ω)‖ + ‖clip (c * Y true k ω)‖ ≤ 2
        linarith)
    have hlim (ω : Ω) : Tendsto (fun k ↦ H k ω) atTop (𝓝 (f (g ω) + f (g ω))) := by
      by_cases hg : g ω = 0
      · have hz : f (g ω) + f (g ω) = 0 := by simp [hg, f, clip]
        rw [hz, tendsto_zero_iff_norm_tendsto_zero]
        have hsum0 : Tendsto (fun k ↦ c * (Y false k ω + Y true k ω)) atTop (𝓝 0) := by
          simpa only [hsum, hg, add_zero, mul_zero] using
            ((hG ω).add (hG ω)).const_mul c
        have hn : Tendsto (fun k ↦ ‖c * (Y false k ω + Y true k ω)‖) atTop (𝓝 0) := by
          simpa only [norm_zero] using hsum0.norm
        apply squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hn
        have hl := lipschitzWith_iff_dist_le_mul.mp clip_lipschitz
          (c * Y false k ω) (- (c * Y true k ω))
        simpa only [H, f, Real.dist_eq, Real.norm_eq_abs, NNReal.coe_one, one_mul, sub_neg_eq_add,
          clip_neg, ← mul_add, neg_neg] using hl
      · have he (k : ℕ) : Y false k ω = G k ω ∧ Y true k ω = G k ω := by
          have h1 := hsame ω hg k
          have h2 := hsum k ω
          constructor <;> linarith
        have hh := hf.continuousAt.tendsto.comp (hG ω)
        exact (hh.add hh).congr fun k ↦ by simp only [H, Function.comp_apply, (he k).1, (he k).2]
    have hconv := tendsto_integral_of_dominated_convergence (fun _ ↦ (2 : ℝ)) hH
      (integrable_const _) (fun k ↦ ae_of_all _ (hb k)) (ae_of_all _ hlim)
    have hiF (flip : Bool) (k : ℕ) : Integrable (fun ω ↦ f (Y flip k ω)) P :=
      (integrable_const (1 : ℝ)).mono'
        (hf.measurable.comp_aemeasurable (hY flip k).aemeasurable).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ clip_bound (c * Y flip k ω))
    let C := ∫ z, f z ∂gaussianReal a (t + t)
    have hconst (k : ℕ) : (∫ ω, H k ω ∂P) = C + C := by
      have hI (flip : Bool) : (∫ ω, f (Y flip k ω) ∂P) = C :=
        (hY flip k).integral_comp hf.measurable.aestronglyMeasurable
      change (∫ ω, f (Y false k ω) + f (Y true k ω) ∂P) = _
      rw [integral_add (hiF false k) (hiF true k), hI false, hI true]
    have hh := tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ (hconst k).symm) hconv
    have hfg : Integrable (fun ω ↦ f (g ω)) P := by
      apply (integrable_const (1 : ℝ)).mono' _ (ae_of_all _ fun ω ↦ clip_bound (c * g ω))
      exact (hf.measurable.comp hgm).aestronglyMeasurable
    rw [integral_add hfg hfg] at hh
    change (∫ z, f z ∂gaussianReal a (t + t)) + (∫ z, f z ∂gaussianReal a (t + t)) =
      (∫ ω, f (g ω) ∂P) + ∫ ω, f (g ω) ∂P at hh
    linarith
  exact tendsto_nhds_unique (tendsto_integral_clip (μ := P) hgm)
    ((tendsto_integral_clip (μ := gaussianReal a (t + t)) (V := id) measurable_id).congr
      (fun k : ℕ ↦ (testInt ((k : ℝ) + 1)).symm))

private lemma integral_realSign {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Measurable f) :
    (∫ ω, realSign (f ω) ∂P) = P.real (f ⁻¹' Ioi 0) - P.real (f ⁻¹' Iio 0) := by
  have h (ω : Ω) : realSign (f ω) =
      (f ⁻¹' Ioi 0).indicator (1 : Ω → ℝ) ω - (f ⁻¹' Iio 0).indicator 1 ω := by
    rcases lt_trichotomy (f ω) 0 with hf' | hf' | hf'
    · simp [realSign, hf', hf'.not_gt]
    · simp [realSign, hf']
    · simp [realSign, hf', hf'.not_gt]
  simp_rw [h]
  have hi (E : Set Ω) (hm : MeasurableSet E) : Integrable (E.indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hm
  rw [integral_sub (hi _ (hf measurableSet_Ioi)) (hi _ (hf measurableSet_Iio)),
    integral_indicator_one (hf measurableSet_Ioi), integral_indicator_one (hf measurableSet_Iio)]

private lemma gaussian_sign (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (∫ z, realSign z ∂gaussianReal a v) =
      1 - 2 * cdf (gaussianReal 0 1) (-a / Real.sqrt (v : ℝ)) := by
  change (∫ z, realSign (id z) ∂gaussianReal a v) = _
  rw [integral_realSign measurable_id, preimage_id, preimage_id, ← compl_Iic,
    probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real, cdf_gaussianReal_eq_std _ _ hv,
    measureReal_Iio_gaussianReal _ _ hv, zero_sub]
  ring

private lemma edge_tail_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (D : Drivers n P) {k m : ℕ} (hm : 0 < m) (hmn : m < n)
    {i j : Fin n} (hij : j.val = i.val + 1)
    (hsep : let A := run .line n k m
      (i ∈ A ∧ j ∉ A) ∨ (j ∈ A ∧ i ∉ A))
    {t : ℝ≥0} (ht : 0 < t) (ε : ℝ)
    (hε : (n : ℝ≥0∞) * ENNReal.ofReal (t : ℝ) < ENNReal.ofReal ε) :
    P (scaledLengthTail n ε (D.branchLength .line k m)) ≤ ENNReal.ofReal
      (1 - 2 * cdf (gaussianReal 0 1) (-(1 / (n : ℝ)) / Real.sqrt ((t : ℝ) + t))) := by
  classical
  let S : Set Ω := {ω | ∀ l, Continuous (fun s ↦ D.noise l s ω) ∧ D.noise l 0 ω = 0}
  have hS : ∀ᵐ ω ∂P, ω ∈ S := by
    refine ae_all_iff.mpr fun l ↦ ?_
    exact (D.brownian l).cont.and (D.brownian l).eval_zero_ae_eq_zero
  let Ωc := NullMeasurableSpace Ω P
  let Q : Measure Ωc := P.completion
  let B : Noise n Ωc := fun l s ω ↦ if ω ∈ S then D.noise l s ω else 0
  have hBQ : ∀ l, (fun ω (s : ℝ≥0) ↦ D.noise l s ω) =ᵐ[Q] (fun ω s ↦ B l s ω) := by
    intro l
    filter_upwards [hS] with ω hω
    change ω ∈ S at hω
    funext s
    change D.noise l s ω = if ω ∈ S then D.noise l s ω else 0
    rw [ite_eq_left hω]
  have hSm : MeasurableSet (α := Ωc) S := by
    change NullMeasurableSet S P
    apply NullMeasurableSet.of_compl
    exact NullMeasurableSet.of_null (ae_iff.mp hS)
  have hmB (l : Fin n) (s : ℝ≥0) : Measurable (B l s) :=
    ((D.brownian l).aemeasurable s).nullMeasurable.measurable'.ite hSm measurable_const
  have hBc (l : Fin n) : IsPreBrownianReal (B l) Q := by
    constructor
    intro I
    have h := (D.brownian l).hasLaw I
    have hmeas := h.aemeasurable.nullMeasurable.measurable'
    have hold : HasLaw (fun ω : Ωc ↦ I.restrict (fun s ↦ D.noise l s ω))
        (BrownianReal.projectiveFamily I) Q := by
      refine ⟨hmeas.aemeasurable, Measure.ext fun E hE ↦ ?_⟩
      exact (Measure.map_apply (μ := Q) hmeas hE).trans (h.measure_eq (p := (· ∈ E)) hE)
    exact hold.congr ((hBQ l).symm.fun_comp I.restrict)
  have hind : iIndepFun (fun l ω s ↦ B l s ω) Q := by
    apply (iIndepFun_congr hBQ).mp
    refine (iIndepFun_iff_measure_inter_preimage_eq_mul (μ := Q)
      (f := fun l (ω : Ωc) s ↦ D.noise l s ω)).mpr ?_
    intro F E hE
    exact D.independent.measure_inter_preimage_eq_mul F hE
  have hcon (l : Fin n) (ω : Ωc) : Continuous (fun s ↦ B l s ω) := by
    by_cases h : ω ∈ S
    · simpa [B, h] using (h l).1
    · simpa [B, h] using (continuous_const (y := (0 : ℝ)))
  have h0 (l : Fin n) (ω : Ωc) : B l 0 ω = 0 := by
    by_cases h : ω ∈ S
    · simp [B, h, (h l).2]
    · simp [B, h]
  have hij' : i < j := by change i.val < j.val; omega
  let x := shiftedPaths B
  let r (ω : Ωc) := reps (x ω) n
  let g (ω : Ωc) := trace (x ω) (r ω) j t - trace (x ω) (r ω) i t
  have hxc (ω : Ωc) (l : Fin n) : Continuous (x ω l) := continuous_const.add (hcon l ω)
  have hr (ω : Ωc) := validReps (hxc ω) (shifted_strictMono h0 ω) (le_refl n)
  have hg (ω : Ωc) : 0 ≤ g ω :=
    sub_nonneg.mpr (coalesced_order (hr ω) (shifted_strictMono h0 ω) hij' t)
  have hgm : Measurable g := by
    have hval (l : Fin n) : Measurable (fun ω ↦ trace (x ω) (r ω) l t) :=
      measurable_select (measurable_reps hxc (shifted_strictMono h0) le_rfl
        (fun l s _ ↦ (hmB l s).const_add _) l t le_rfl) (fun l ↦ (hmB l t).const_add _)
    exact (hval j).sub (hval i)
  have hQ : IsProbabilityMeasure Q := ⟨measure_univ (μ := P)⟩
  have hprob := gap_sign_integral hmB hBc hind hcon h0 hij' t
  dsimp only at hprob
  change (∫ ω, realSign (g ω) ∂Q) = _ at hprob
  have ha : gridStart n j - gridStart n i = 1 / (n : ℝ) := by
    have he : (j.val : ℝ) = i.val + 1 := by exact_mod_cast hij
    rw [gridStart, gridStart, ← sub_div, he]
    ring
  rw [integral_realSign hgm, show g ⁻¹' Iio 0 = ∅ by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun ω h ↦ (hg ω).not_gt h,
    measureReal_empty, sub_zero, ha, gaussian_sign _ (by positivity)] at hprob
  have hQ' : Q (g ⁻¹' Ioi 0) = ENNReal.ofReal
      (1 - 2 * cdf (gaussianReal 0 1) (-(1 / (n : ℝ)) / Real.sqrt ((t : ℝ) + t))) := by
    simp only [NNReal.coe_add] at hprob
    rw [← hprob, ofReal_measureReal]
  rw [← hQ']
  change P (scaledLengthTail n ε (D.branchLength .line k m)) ≤ P (g ⁻¹' Ioi 0)
  apply measure_mono_ae
  filter_upwards [hS] with ω hω htail
  change 0 < g ω
  by_contra! hle
  have he : trace (x ω) (r ω) j t = trace (x ω) (r ω) i t :=
    sub_eq_zero.mp (le_antisymm hle (hg ω))
  have hlen : D.branchLength .line k m ω ≤ ENNReal.ofReal (t : ℝ) := by
    have heq : D.paths .line ω = trace (x ω) (r ω) := by
      rw [trace_reps_full]
      have hx : (fun l s ↦ Geometry.project .line
          (((l.val : ℝ) + 1) / n + D.noise l s ω)) = x ω := by
        funext l s
        rw [Geometry.project]
        simp only [x, shiftedPaths, gridStart, B]
        split_ifs with h
        · rfl
        · exact (h hω).elim
      exact congrArg coalesce hx
    rw [Drivers.branchLength, ite_eq_left ⟨hm, hmn⟩, heq]
    rcases hsep with ⟨hi, hj⟩ | ⟨hj, hi⟩
    · exact occupation_le_of_joined (hr ω) hi hj he.symm
    · exact occupation_le_of_joined (hr ω) hj hi he
  exact (not_lt_of_ge (show ENNReal.ofReal ε ≤ (n : ℝ≥0∞) *
    D.branchLength .line k m ω from htail)) ((mul_le_mul_right hlen _).trans_lt hε)

private lemma edge_tail_bound_sides {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (D : Drivers n P) (rightEnd : Bool) {m : ℕ}
    (hm : 0 < m) (hmn : m < n) {t : ℝ≥0} (ht : 0 < t) (ε : ℝ)
    (hε : (n : ℝ≥0∞) * ENNReal.ofReal (t : ℝ) < ENNReal.ofReal ε) :
    P (scaledLengthTail n ε (D.branchLength .line (if rightEnd then n - m else 0) m)) ≤
      ENNReal.ofReal
        (1 - 2 * cdf (gaussianReal 0 1) (-(1 / (n : ℝ)) / Real.sqrt ((t : ℝ) + t))) := by
  let b := if rightEnd then n - m else m
  have hb0 : 0 < b := by cases rightEnd <;> simp [b] <;> omega
  have hbn : b < n := by cases rightEnd <;> simp [b] <;> omega
  let i : Fin n := ⟨b - 1, by omega⟩
  let j : Fin n := ⟨b, hbn⟩
  have hij : j.val = i.val + 1 := by change b = b - 1 + 1; omega
  apply edge_tail_bound D hm hmn hij _ ht ε hε
  cases rightEnd
  · left
    change i ∈ run .line n 0 m ∧ j ∉ run .line n 0 m
    simp [run, i, j, b, hmn.le, show m - 1 < m by omega]
  · right
    change j ∈ run .line n (n - m) m ∧ i ∉ run .line n (n - m) m
    have hs : n - m + m = n := Nat.sub_add_cancel hmn.le
    simp [run, i, j, b, hs]
    omega

end Helpers

/-- For fixed `m > 0`, the scaled left and right linear edge lengths each converge to zero
in probability (§4.2). For each finite positive threshold the event includes equality and,
when `n > 0`, an infinite length. The infinite expectations are stated in `edge_branch_mean`. -/
public theorem edgeLength_negligible {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (D : ∀ n, Drivers n (P n)) (rightEnd : Bool) {m : ℕ} (hm : 0 < m) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P n (scaledLengthTail n ε
      ((D n).branchLength .line (if rightEnd then n - m else 0) m))) atTop (𝓝 0) := by
  intro ε hε
  let estimate (n : ℕ) := ENNReal.ofReal
    (1 - 2 * cdf (gaussianReal 0 1) (-Real.sqrt ((n : ℝ)⁻¹) / Real.sqrt ε))
  have hparam : Tendsto (fun n : ℕ ↦ -Real.sqrt ((n : ℝ)⁻¹) / Real.sqrt ε) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa using (((Real.continuous_sqrt.tendsto 0).comp h).neg.div_const (Real.sqrt ε))
  have hlim : Tendsto estimate atTop (𝓝 0) := by
    have hc := ((continuous_cdf_gaussianReal 0 (v := 1) one_ne_zero).tendsto 0).comp hparam
    have hh := (tendsto_const_nhds (x := (1 : ℝ))).sub (hc.const_mul 2)
    simpa [estimate, cdf_gaussianReal_zero] using ENNReal.tendsto_ofReal hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ ↦ (0 : ℝ≥0∞))
    tendsto_const_nhds hlim (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_gt_atTop m] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (hm.trans hn)
  -- Using half the threshold leaves room for the closed upper-tail event.
  let t := (ε / (2 * (n : ℝ))).toNNReal
  have ht : (t : ℝ) = ε / (2 * (n : ℝ)) := Real.coe_toNNReal _ (by positivity)
  have hpos : 0 < t := NNReal.coe_pos.mp (by rw [ht]; positivity)
  have hmul : (n : ℝ) * (t : ℝ) = ε / 2 := by rw [ht]; field_simp
  have hlt : (n : ℝ≥0∞) * ENNReal.ofReal (t : ℝ) < ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hn'.le, hmul]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith)
  have hb := edge_tail_bound_sides (D n) rightEnd hm hn hpos ε hlt
  have hs : - (1 / (n : ℝ)) / Real.sqrt ((t : ℝ) + t) =
      -Real.sqrt ((n : ℝ)⁻¹) / Real.sqrt ε := by
    have he : (t : ℝ) + t = ε * (n : ℝ)⁻¹ := by rw [ht]; field_simp; ring
    rw [he, Real.sqrt_mul hε.le, one_div]
    have hsq := Real.sq_sqrt (inv_nonneg.mpr hn'.le)
    have hp : 0 < Real.sqrt ((n : ℝ)⁻¹) := by positivity
    have hsε : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
    calc
      _ = -(Real.sqrt ((n : ℝ)⁻¹) * Real.sqrt ((n : ℝ)⁻¹)) /
            (Real.sqrt ε * Real.sqrt ((n : ℝ)⁻¹)) := by rw [← pow_two, hsq]
      _ = _ := by field_simp
  rwa [hs] at hb

end ProbabilityTheory.CoalescingBrownian
