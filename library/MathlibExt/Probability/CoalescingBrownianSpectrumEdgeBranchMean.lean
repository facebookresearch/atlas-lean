/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.CoalescingBrownian

import MathlibExt.Probability.Process.BrownianStrongMarkovMapISupEqMapAbs

/-!
# Infinite mean of the line's edge branches

`ProbabilityTheory.CoalescingBrownian.edge_branch_mean` proves that each end run of
a proper positive size has infinite mean occupation length on the line.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.CoalescingBrownian

section Helpers

private lemma attach_other {n : ℕ} (x : Fin n → ℝ≥0 → ℝ) {i j : Fin n} (h : j ≠ i) :
    attachPath x i j = x j := by
  classical
  simp [attachPath, h]

private lemma attach_before {n : ℕ} (x : Fin n → ℝ≥0 → ℝ) (i : Fin n) {t : ℝ≥0}
    (h : ∀ s ≤ t, ¬ ∃ j < i, x i s = x j s) : attachPath x i i t = x i t := by
  classical
  let τ := sInf {s | ∃ j < i, x i s = x j s}
  let H := Finset.univ.filter fun j => j < i ∧ x i τ = x j τ
  simp only [attachPath, Function.update_self]
  change (if hH : H.Nonempty then if τ ≤ t then x (H.min' hH) t else x i t else x i t) = _
  split
  · rename_i hH
    have hc : ∃ j < i, x i τ = x j τ := by
      obtain ⟨j, hj⟩ := hH
      exact ⟨j, (Finset.mem_filter.mp hj).2⟩
    rw [ite_eq_right (fun ht => h τ ht hc)]
  · rfl

private lemma attach_at_contact {n : ℕ} (x : Fin n → ℝ≥0 → ℝ) (i : Fin n)
    (hc : ∀ j, Continuous (x j)) {T : ℝ≥0} (hit : ∃ s ≤ T, ∃ j < i, x i s = x j s) :
    ∃ (s : ℝ≥0) (j : Fin n), s ≤ T ∧ j < i ∧ x i s = x j s ∧
      ∀ t, attachPath x i i t = if s ≤ t then x j t else x i t := by
  classical
  let H : Set ℝ≥0 := {s | ∃ j < i, x i s = x j s}
  have hclosed : IsClosed H := by
    rw [show H = ⋃ j : {j : Fin n // j < i}, {s | x i s = x j s} by
      ext s
      simp [H]]
    exact isClosed_iUnion_of_finite fun j => isClosed_eq (hc i) (hc j)
  obtain ⟨u, hu, hhit⟩ := hit
  obtain ⟨s, hs⟩ := (isCompact_Icc.inter_right hclosed).exists_isLeast
    (show (Icc 0 T ∩ H).Nonempty from ⟨u, ⟨zero_le, hu⟩, hhit⟩)
  have hleast : IsLeast H s := ⟨hs.1.2, fun v hv =>
    (le_total v T).elim (fun h => hs.2 ⟨⟨zero_le, h⟩, hv⟩)
      (fun h => hs.1.1.2.trans h)⟩
  let J : Finset (Fin n) := Finset.univ.filter fun j => j < i ∧ x i s = x j s
  have hJ : J.Nonempty := by
    obtain ⟨j, hj⟩ := hleast.1
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  have hj : J.min' hJ < i ∧ x i s = x (J.min' hJ) s :=
    (Finset.mem_filter.mp (J.min'_mem hJ)).2
  have hjleast : IsLeast {j | j < i ∧ x i s = x j s} (J.min' hJ) :=
    ⟨hj, fun j h => J.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
  refine ⟨s, J.min' hJ, hs.1.1.2, hj.1, hj.2, fun t => ?_⟩
  by_cases ht : s ≤ t
  · simpa only [ite_eq_left ht] using attachPath_after x hleast hjleast ht
  · rw [ite_eq_right ht]
    exact attach_before x i fun v hv hh => ht ((hleast.2 hh).trans hv)

private noncomputable def coalescedPrefix {n : ℕ} (x : Fin n → ℝ≥0 → ℝ)
    (p : ℕ) (hp : p ≤ n) : Fin n → ℝ≥0 → ℝ :=
  (List.ofFn fun j : Fin p => (⟨j, j.isLt.trans_le hp⟩ : Fin n)).foldl attachPath x

private lemma coalescedPrefix_succ {n : ℕ} (x : Fin n → ℝ≥0 → ℝ)
    {p : ℕ} (hp : p < n) :
    coalescedPrefix x (p + 1) hp.succ_le =
      attachPath (coalescedPrefix x p hp.le) ⟨p, hp⟩ := by
  simp only [coalescedPrefix, List.ofFn_succ_last, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  rfl

-- The prefix induction tracks the raw source of each path up to time one.
-- After time one every processed label follows its representative.
private lemma coalesce_two_groups {n : ℕ} (x : Fin n → ℝ≥0 → ℝ)
    (r : Fin n → Fin n) (hr : ∀ i, r i ≤ i) {T : ℝ≥0}
    (hc : ∀ i, Continuous (x i))
    (hsep : ∀ i j, r i ≠ r j → ∀ t ≤ 1, x i t ≠ x j t)
    (hrep : ∀ i j, r i ≠ r j → ∀ t ∈ Icc 1 T, x (r i) t ≠ x (r j) t)
    (hhit : ∀ i, r i ≠ i → ∃ s ≤ 1, x i s = x (r i) s) :
    ∀ i t, t ∈ Icc 1 T → coalesce x i t = x (r i) t := by
  classical
  have step (p : ℕ) (hp : p ≤ n) :
      let y := coalescedPrefix x p hp
      (∀ j, Continuous (y j)) ∧
        (∀ j, p ≤ j.val → y j = x j) ∧
        (∀ j t, t ≤ 1 → ∃ l, r l = r j ∧ y j t = x l t) ∧
        (∀ j, r j = j → ∀ t, t ≤ 1 ∨ t ≤ T → y j t = x j t) ∧
        (∀ j, j.val < p → ∀ t ∈ Icc 1 T, y j t = x (r j) t) := by
    induction p with
    | zero =>
      exact ⟨hc, fun _ _ => rfl, fun j _ _ => ⟨j, rfl, rfl⟩, fun _ _ _ _ => rfl,
        fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
    | succ p ih =>
      let i : Fin n := ⟨p, hp⟩
      let y := coalescedPrefix x p (Nat.le_of_succ_le hp)
      obtain ⟨hyc, hyraw, hysource, hyrep, hyend⟩ := ih (Nat.le_of_succ_le hp)
      have hyi : y i = x i := hyraw i le_rfl
      rw [coalescedPrefix_succ x (show p < n from hp)]
      change (∀ j, Continuous (attachPath y i j)) ∧
        (∀ j, p + 1 ≤ j.val → attachPath y i j = x j) ∧
        (∀ j t, t ≤ 1 → ∃ l, r l = r j ∧ attachPath y i j t = x l t) ∧
        (∀ j, r j = j → ∀ t, t ≤ 1 ∨ t ≤ T → attachPath y i j t = x j t) ∧
        (∀ j, j.val < p + 1 → ∀ t ∈ Icc 1 T, attachPath y i j t = x (r j) t)
      have hbefore : ∀ s ≤ 1, ∀ j < i, y i s = y j s → r j = r i := by
        intro s hs j _ he
        obtain ⟨l, hl, hval⟩ := hysource j s hs
        by_contra h
        exact hsep i l (fun e => h (hl.symm.trans e.symm)) s hs
          ((congrFun hyi s).symm.trans (he.trans hval))
      have hnew : Continuous (attachPath y i i) ∧
          (∀ t ≤ 1, ∃ l, r l = r i ∧ attachPath y i i t = x l t) ∧
          (r i = i → ∀ t, t ≤ 1 ∨ t ≤ T → attachPath y i i t = x i t) ∧
          (∀ t ∈ Icc 1 T, attachPath y i i t = x (r i) t) := by
        by_cases hi : r i = i
        · have hno (s : ℝ≥0) (hs : s ≤ 1 ∨ s ≤ T) : ¬ ∃ j < i, y i s = y j s := by
            rintro ⟨j, hj, he⟩
            have hdiff : r j ≠ r i := fun eq => (hj.not_ge) (hi ▸ eq ▸ hr j)
            by_cases hs1 : s ≤ 1
            · exact hdiff (hbefore s hs1 j hj he)
            · have hv := hyend j (show j.val < p from hj) s ⟨le_of_not_ge hs1,
                hs.resolve_left hs1⟩
              exact hrep i j hdiff.symm s ⟨le_of_not_ge hs1, hs.resolve_left hs1⟩
                (by rw [hi, ← hv]; exact (congrFun hyi s).symm.trans he)
          have heq (t : ℝ≥0) (ht : t ≤ 1 ∨ t ≤ T) : attachPath y i i t = x i t :=
            (attach_before y i fun s hs => hno s (ht.imp (hs.trans ·) (hs.trans ·))).trans
              (congrFun hyi t)
          have hcont : Continuous (attachPath y i i) := by
            by_cases hex : ∃ s, ∃ j < i, y i s = y j s
            · obtain ⟨u, hu⟩ := hex
              obtain ⟨s, j, _, _, he, hform⟩ :=
                attach_at_contact y i hyc ⟨u, le_rfl, hu⟩
              rw [funext hform]
              exact (hyc j).if_le (hyc i) continuous_const continuous_id
                (fun t ht => ht ▸ he.symm)
            · rw [attachPath_of_no_contact y i (not_exists.mp hex)]
              exact hyc i
          exact ⟨hcont, fun t ht => ⟨i, rfl, heq t (.inl ht)⟩, fun _ => heq,
            fun t ht => (heq t (.inr ht.2)).trans (congrArg (fun j => x j t) hi.symm)⟩
        · have hri : r i < i := lt_of_le_of_ne (hr i) hi
          obtain ⟨u, hu, he⟩ := hhit i hi
          have hrr : r (r i) = r i := by
            by_contra h
            exact hsep i (r i) (Ne.symm h) u hu he
          obtain ⟨s, j, hs, hj, hcontact, hform⟩ :=
            attach_at_contact y i hyc (T := 1) ⟨u, hu, r i, hri, by
              exact (congrFun hyi u).trans (he.trans (hyrep (r i) hrr u (.inl hu)).symm)⟩
          have hsame := hbefore s hs j hj hcontact
          refine ⟨?_, ?_, fun h => (hi h).elim, ?_⟩
          · rw [funext hform]
            exact (hyc j).if_le (hyc i) continuous_const continuous_id
              (fun t ht => ht ▸ hcontact.symm)
          · intro t ht
            rw [hform]
            by_cases hst : s ≤ t
            · obtain ⟨l, hl, heq⟩ := hysource j t ht
              exact ⟨l, hl.trans hsame, by simpa only [ite_eq_left hst] using heq⟩
            · exact ⟨i, rfl, by simpa only [ite_eq_right hst] using congrFun hyi t⟩
          · intro t ht
            rw [hform, ite_eq_left (hs.trans ht.1)]
            exact (hyend j (show j.val < p from hj) t ht).trans (congrArg (fun l => x l t) hsame)
      refine ⟨fun j => ?_, fun j hj => ?_, fun j t ht => ?_, fun j hj t ht => ?_,
        fun j hj t ht => ?_⟩
      · rcases eq_or_ne j i with rfl | h
        · exact hnew.1
        · rw [attach_other y h]
          exact hyc j
      · rw [attach_other y (show j ≠ i by intro h; have : j.val = p := congrArg Fin.val h; omega)]
        exact hyraw j (by omega)
      · rcases eq_or_ne j i with rfl | h
        · exact hnew.2.1 t ht
        · simpa only [attach_other y h] using hysource j t ht
      · rcases eq_or_ne j i with rfl | h
        · exact hnew.2.2.1 hj t ht
        · simpa only [attach_other y h] using hyrep j hj t ht
      · rcases eq_or_ne j i with rfl | h
        · exact hnew.2.2.2 t ht
        · have hn : j.val ≠ p := fun e => h (Fin.ext e)
          simpa only [attach_other y h] using hyend j (by omega) t ht
  intro i t ht
  have heq : coalescedPrefix x n le_rfl = coalesce x := by
    simp [coalescedPrefix, coalesce, List.ofFn_eq_map]
  rw [← heq]
  exact (step n le_rfl).2.2.2.2 i i.isLt t ht

private noncomputable def timeSample (t : ℝ≥0) : ℕ → Icc (0 : ℝ≥0) t := by
  have : Nonempty (Icc (0 : ℝ≥0) t) := ⟨⟨0, le_rfl, zero_le⟩⟩
  exact TopologicalSpace.denseSeq _

private noncomputable def sampledMax (t : ℝ≥0) (f : ℝ≥0 → ℝ) : ℝ :=
  ⨆ j : ℕ, f (timeSample t j)

private lemma sampledMax_eq (t : ℝ≥0) {f : ℝ≥0 → ℝ} (hf : Continuous f) :
    sampledMax t f = ⨆ s : Icc (0 : ℝ≥0) t, f s := by
  have : Nonempty (Icc (0 : ℝ≥0) t) := ⟨⟨0, le_rfl, zero_le⟩⟩
  have hb : BddAbove (range fun s : Icc (0 : ℝ≥0) t => f s) :=
    (isCompact_range (hf.comp continuous_subtype_val)).bddAbove
  have hd : BddAbove (range fun j : ℕ => f (timeSample t j)) :=
    hb.mono (range_comp_subset_range (timeSample t) (fun s : Icc (0 : ℝ≥0) t => f s))
  unfold sampledMax
  apply le_antisymm
  · exact ciSup_le fun j => le_ciSup hb (timeSample t j)
  · apply ciSup_le
    intro s
    exact (TopologicalSpace.denseRange_denseSeq (Icc (0 : ℝ≥0) t)).induction_on s
      (isClosed_le (hf.comp continuous_subtype_val) continuous_const)
      (fun j => show f (timeSample t j) ≤ _ from le_ciSup hd j)

private def belowBarrier (t : ℝ≥0) (a b : ℝ) : Set (ℝ≥0 → ℝ) :=
  {f | sampledMax t f < a ∧ f t ≤ b}

private lemma measurable_belowBarrier (t : ℝ≥0) (a b : ℝ) :
    MeasurableSet (belowBarrier t a b) := by
  rw [belowBarrier, ofPred_and]
  exact (measurableSet_lt (.iSup fun j => measurable_pi_apply ((timeSample t j : ℝ≥0)))
    measurable_const).inter (measurableSet_le (measurable_pi_apply t) measurable_const)

private lemma belowBarrier_le {t : ℝ≥0} {a b : ℝ} {f : ℝ≥0 → ℝ}
    (hf : Continuous f) (h : f ∈ belowBarrier t a b) {s : ℝ≥0} (hs : s ≤ t) :
    f s < a := by
  have hb : BddAbove (range fun u : Icc (0 : ℝ≥0) t => f u) :=
    (isCompact_range (hf.comp continuous_subtype_val)).bddAbove
  exact (le_ciSup hb (⟨s, zero_le, hs⟩ : Icc (0 : ℝ≥0) t)).trans_lt
    (sampledMax_eq t hf ▸ h.1)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma nullMeasurable_belowBarrier {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (t : ℝ≥0) (a b : ℝ) :
    NullMeasurableSet ((fun ω s => B s ω) ⁻¹' belowBarrier t a b) P :=
  (nullMeasurableSet_lt (.iSup fun _ => hB.aemeasurable _) aemeasurable_const).inter
    (nullMeasurableSet_le (hB.aemeasurable t) aemeasurable_const)

-- Reflection subtracts the paths that hit the barrier from the terminal lower tail.
private lemma measure_belowBarrier {B : ℝ≥0 → Ω → ℝ} [IsProbabilityMeasure P]
    (hB : IsBrownianReal B P) {t : ℝ≥0} (ht : 0 < t) {a b : ℝ} (ha : 0 < a) (hb : b ≤ a) :
    P ((fun ω s => B s ω) ⁻¹' belowBarrier t a b) =
      gaussianReal 0 t (Ioc (b - 2 * a) b) := by
  classical
  let C (s : ℝ≥0) (ω : Ω) := if Continuous (fun u => B u ω) then B s ω else 0
  have hc (ω : Ω) : Continuous fun s => C s ω := by
    by_cases h : Continuous (fun s => B s ω)
    · simp [C, h]
    · simpa only [C, ite_eq_right h] using (continuous_const : Continuous fun _ : ℝ≥0 => (0 : ℝ))
  have heq : ∀ᵐ ω ∂P, (fun s => B s ω) = fun s => C s ω :=
    hB.cont.mono fun ω h => by simp [C, h]
  have hC : IsBrownianReal C P :=
    ⟨hB.toIsPreBrownianReal.congr (fun s => heq.mono fun _ h => congrFun h s), ae_of_all _ hc⟩
  have hBC : (fun ω s => B s ω) ⁻¹' belowBarrier t a b =ᵐ[P]
      (fun ω s => C s ω) ⁻¹' belowBarrier t a b :=
    heq.mono fun ω h => by simp only [mem_preimage, h]
  rw [measure_congr hBC]
  let E : Set Ω := {ω | C t ω ≤ b}
  let F : Set Ω := {ω | a ≤ sampledMax t (fun s => C s ω) ∧ C t ω ≤ b}
  have hF : NullMeasurableSet F P :=
    (nullMeasurableSet_le aemeasurable_const (.iSup fun _ => hC.aemeasurable _)).inter
      (nullMeasurableSet_le (hC.aemeasurable t) aemeasurable_const)
  have hreflection : P F = P {ω | 2 * a - b ≤ C t ω} := by
    simpa only [F, sampledMax_eq t (hc _)] using
      MathlibExt.Probability.BrownianStrongMarkovWanted.IsBrownianReal.reflection_principle
        hC hc ht ha.le hb
  have htail : P {ω | 2 * a - b ≤ C t ω} = gaussianReal 0 t (Iic (b - 2 * a)) := by
    have hneg := gaussianReal_neg (hC.hasLaw_eval t)
    rw [neg_zero] at hneg
    rw [show {ω | 2 * a - b ≤ C t ω} = {ω | (-C t) ω ≤ b - 2 * a} by
      ext ω
      change 2 * a - b ≤ C t ω ↔ -C t ω ≤ b - 2 * a
      constructor <;> intro h <;> linarith]
    exact hneg.measure_eq (p := fun x => x ≤ b - 2 * a) measurableSet_Iic
  have he : (fun ω s => C s ω) ⁻¹' belowBarrier t a b = E \ F := by
    ext ω
    change (sampledMax t (fun s => C s ω) < a ∧ C t ω ≤ b) ↔
      C t ω ≤ b ∧ ¬(a ≤ sampledMax t (fun s => C s ω) ∧ C t ω ≤ b)
    constructor
    · rintro ⟨hs, ht⟩
      exact ⟨ht, fun h => hs.not_ge h.1⟩
    · rintro ⟨ht, hn⟩
      exact ⟨lt_of_not_ge (fun h => hn ⟨h, ht⟩), ht⟩
  have hE : P E = gaussianReal 0 t (Iic b) :=
    (hC.hasLaw_eval t).measure_eq (p := fun x => x ≤ b) measurableSet_Iic
  have hFE : F ⊆ E := fun _ h => h.2
  rw [he, measure_sdiff hFE hF (measure_ne_top _ _), hE, hreflection, htail,
    ← measure_sdiff (Iic_subset_Iic.mpr (by linarith : b - 2 * a ≤ b))
      measurableSet_Iic.nullMeasurableSet (measure_ne_top _ _), Iic_sdiff_Iic]

private lemma gaussian_Ioc_pos {t : ℝ≥0} (ht : 0 < t) {l u : ℝ} (h : l < u) :
    0 < gaussianReal 0 t (Ioc l u) := by
  rw [gaussianReal_apply _ (ne_of_gt ht), lintegral_pos_iff_support (measurable_gaussianPDF _ _),
    support_gaussianPDF (ne_of_gt ht), Measure.restrict_apply_univ, Real.volume_Ioc]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr h)

private lemma gaussian_barrier_lower {a : ℝ} (ha : 0 < a) :
    ∃ c > (0 : ℝ), ∀ t : ℝ≥0, 1 ≤ t →
      ENNReal.ofReal (c / Real.sqrt t) ≤ gaussianReal 0 t (Ioc (-2 * a) 0) := by
  let c := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(2 * a) ^ 2 / 2)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨2 * a * c, by positivity, fun t ht => ?_⟩
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hs : 0 < Real.sqrt (t : ℝ) := by positivity
  have hpdf (x : ℝ) (hx : x ∈ Ioc (-2 * a) 0) :
      c / Real.sqrt t ≤ gaussianPDFReal 0 t x := by
    have hx2 : x ^ 2 ≤ (2 * a) ^ 2 := by
      nlinarith [hx.1, hx.2, mul_nonneg (show 0 ≤ 2 * a + x by linarith [hx.1])
        (show 0 ≤ 2 * a - x by linarith [hx.2])]
    have hexp : -(2 * a) ^ 2 / 2 ≤ -(x ^ 2) / (2 * (t : ℝ)) := by
      apply (le_div_iff₀ (by positivity)).2
      rw [show -(2 * a) ^ 2 / 2 * (2 * (t : ℝ)) = -((2 * a) ^ 2 * (t : ℝ)) by ring]
      have := mul_le_mul_of_nonneg_left ht' (sq_nonneg (2 * a))
      nlinarith
    simp only [gaussianPDFReal_def, sub_zero, Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
    dsimp [c]
    rw [div_eq_mul_inv, mul_inv, mul_right_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
  rw [gaussianReal_apply _ (ne_of_gt ht0)]
  calc
    ENNReal.ofReal (2 * a * c / Real.sqrt t) =
        ∫⁻ _ : ℝ in Ioc (-2 * a) 0, ENNReal.ofReal (c / Real.sqrt t) := by
      rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    _ ≤ _ := lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).2
      (ae_of_all _ fun x hx => ENNReal.ofReal_le_ofReal (hpdf x hx)))

private lemma measure_initial_bands {n : ℕ} {B : Fin n → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) [IsProbabilityMeasure P] (i₀ : Fin n) {a : ℝ} (ha : 0 < a) :
    ∃ K : ℕ, ∀ i : Fin n,
      0 < P ((fun ω t => B i t ω) ⁻¹' (belowBarrier 1 a 0 \ belowBarrier 1 a (-(K : ℝ)))) ∧
      0 < P ((fun ω t => B i t ω) ⁻¹' belowBarrier 1 a (-(K : ℝ) - 2)) := by
  let X (i : Fin n) (ω : Ω) (t : ℝ≥0) := B i t ω
  let near (K : ℕ) := belowBarrier 1 a 0 \ belowBarrier 1 a (-(K : ℝ))
  have hunion : (⋃ K, X i₀ ⁻¹' near K) = X i₀ ⁻¹' belowBarrier 1 a 0 := by
    ext ω
    simp only [mem_iUnion, mem_preimage]
    refine ⟨fun ⟨K, h⟩ => h.1, fun h => ?_⟩
    obtain ⟨K, hK⟩ := exists_nat_gt (-B i₀ 1 ω)
    refine ⟨K, h, fun hb => ?_⟩
    have hle := hb.2
    change B i₀ 1 ω ≤ -(K : ℝ) at hle
    linarith
  have hpos : 0 < P (X i₀ ⁻¹' belowBarrier 1 a 0) := by
    rw [measure_belowBarrier (hB i₀) one_pos ha ha.le]
    exact gaussian_Ioc_pos one_pos (by linarith)
  obtain ⟨K, hK⟩ : ∃ K, 0 < P (X i₀ ⁻¹' near K) := by
    by_contra! h
    exact hpos.ne' (hunion ▸ measure_iUnion_null_iff.mpr (fun K => nonpos_iff_eq_zero.mp (h K)))
  have hnear (i : Fin n) : P (X i ⁻¹' near K) = P (X i₀ ⁻¹' near K) := by
    have he (j : Fin n) : P (X j ⁻¹' near K) =
        gaussianReal 0 1 (Ioc (0 - 2 * a) 0) -
          gaussianReal 0 1 (Ioc (-(K : ℝ) - 2 * a) (-(K : ℝ))) := by
      have hk : -(K : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg K)
      have hm := nullMeasurable_belowBarrier (hB j) 1 a (-(K : ℝ))
      dsimp only [near]
      have hsub : X j ⁻¹' belowBarrier 1 a (-(K : ℝ)) ⊆ X j ⁻¹' belowBarrier 1 a 0 :=
        fun _ h => ⟨h.1, h.2.trans hk⟩
      rw [preimage_sdiff, measure_sdiff hsub hm
        (measure_ne_top _ _), measure_belowBarrier (hB j) one_pos ha ha.le,
        measure_belowBarrier (hB j) one_pos ha (hk.trans ha.le)]
    rw [he i, he i₀]
  refine ⟨K, fun i => ⟨(hnear i).symm ▸ hK, ?_⟩⟩
  rw [measure_belowBarrier (hB i) one_pos ha (by linarith [Nat.cast_nonneg (α := ℝ) K])]
  exact gaussian_Ioc_pos one_pos (by linarith)

private noncomputable def extendPast (f : Iic (1 : ℝ≥0) → ℝ) (s : ℝ≥0) : ℝ :=
  if hs : s ≤ 1 then f ⟨s, hs⟩ else 0

private lemma measurable_extendPast : Measurable extendPast := by
  apply Measurable.of_eval
  intro s
  by_cases hs : s ≤ 1
  · simpa [extendPast, hs] using (measurable_pi_apply (⟨s, hs⟩ : Iic (1 : ℝ≥0)))
  · simp [extendPast, hs, measurable_const]

private lemma belowBarrier_extendPast (f : ℝ≥0 → ℝ) (a b : ℝ) :
    extendPast (fun s : Iic (1 : ℝ≥0) => f s) ∈ belowBarrier 1 a b ↔
      f ∈ belowBarrier 1 a b := by
  have he : sampledMax 1 (extendPast (fun s : Iic (1 : ℝ≥0) => f s)) = sampledMax 1 f := by
    apply congrArg (fun g : ℕ → ℝ => ⨆ j, g j)
    funext j
    exact dite_eq_left (timeSample 1 j).2.2
  simp only [belowBarrier, mem_ofPred_eq, he, extendPast, dite_eq_left le_rfl]

private def shiftPath (f : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ := f (1 + s) - f 1

private lemma measurable_shiftPath : Measurable shiftPath :=
  Measurable.of_eval fun _ => (measurable_pi_apply _).sub (measurable_pi_apply _)

private def initialBand (a : ℝ) (K : ℕ) (far : Bool) : Set (ℝ≥0 → ℝ) :=
  if far then belowBarrier 1 a (-(K : ℝ) - 2)
  else belowBarrier 1 a 0 \ belowBarrier 1 a (-(K : ℝ))

private lemma measurable_initialBand (a : ℝ) (K : ℕ) (far : Bool) :
    MeasurableSet (initialBand a K far) := by
  cases far <;> simp only [initialBand, Bool.false_eq_true, ite_false, ite_true]
  · exact (measurable_belowBarrier _ _ _).diff (measurable_belowBarrier _ _ _)
  · exact measurable_belowBarrier _ _ _

private lemma measure_initial_and_shift {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (a : ℝ) (K : ℕ) (far : Bool) (T : ℝ≥0) :
    P ((fun ω s => B s ω) ⁻¹' (initialBand a K far ∩ shiftPath ⁻¹' belowBarrier T a 0)) =
      P ((fun ω s => B s ω) ⁻¹' initialBand a K far) *
        P ((fun ω s => B (1 + s) ω - B 1 ω) ⁻¹' belowBarrier T a 0) := by
  let E := extendPast ⁻¹' initialBand a K far
  have hE : (fun ω (s : Iic (1 : ℝ≥0)) => B s ω) ⁻¹' E =
      (fun ω s => B s ω) ⁻¹' initialBand a K far := by
    ext ω
    have hb (b : ℝ) := belowBarrier_extendPast (fun s => B s ω) a b
    cases far <;> simp [E, initialBand, hb]
  rw [preimage_inter, ← hE]
  exact (hB.toIsPreBrownianReal.indepFun_shift 1).symm.measure_inter_preimage_eq_mul _ _
    (measurable_extendPast (measurable_initialBand _ _ _)) (measurable_belowBarrier _ _ _)

private lemma initialBand_bounds {f : ℝ≥0 → ℝ} {a : ℝ} {K : ℕ} {far : Bool}
    (hf : Continuous f) (h : f ∈ initialBand a K far) :
    (∀ s ≤ 1, f s < a) ∧ f 1 ≤ 0 ∧
      (if far then f 1 ≤ -(K : ℝ) - 2 else -(K : ℝ) < f 1) := by
  cases far
  · change f ∈ belowBarrier 1 a 0 \ belowBarrier 1 a (-(K : ℝ)) at h
    exact ⟨fun _ hs => belowBarrier_le hf h.1 hs, h.1.2,
      lt_of_not_ge fun he => h.2 ⟨h.1.1, he⟩⟩
  · change f ∈ belowBarrier 1 a (-(K : ℝ) - 2) at h
    exact ⟨fun _ hs => belowBarrier_le hf h hs,
      h.2.trans (by linarith [Nat.cast_nonneg (α := ℝ) K]), h.2⟩

private def leftmost {n : ℕ} (k : Fin n) : Fin n := ⟨0, Nat.zero_lt_of_lt k.isLt⟩

private def cutLeader {n : ℕ} (k i : Fin n) : Fin n :=
  if i < k then leftmost k else k

private def farBand {n : ℕ} (k i : Fin n) : Bool :=
  if i < k then decide (i ≠ leftmost k) else decide (i = k)

private def signedPath {n : ℕ} (k i : Fin n) (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  if i < k then f t else -f t

private noncomputable def gridStart {n : ℕ} (i : Fin n) : ℝ := ((i.val : ℝ) + 1) / n

private lemma grid_blocks_of_bands {n : ℕ} (k : Fin n) (hk : 0 < k.val)
    (b : Fin n → ℝ≥0 → ℝ) (hc : ∀ i, Continuous (b i)) (h0 : ∀ i, b i 0 = 0)
    (K : ℕ) {T : ℝ≥0}
    (hband : ∀ i, signedPath k i (b i) ∈ initialBand ((1 / 2 : ℝ) / n) K (farBand k i))
    (hshift : ∀ i, i = leftmost k ∨ i = k →
      shiftPath (signedPath k i (b i)) ∈ belowBarrier T ((1 / 2 : ℝ) / n) 0) :
    ∀ t ∈ Icc 1 (1 + T),
      IsBlock (fun i => gridPaths .line b i t) (run .line n 0 k.val) ∧
        IsBlock (fun i => gridPaths .line b i t) (run .line n k.val (n - k.val)) := by
  let r := cutLeader k
  let x (i : Fin n) (s : ℝ≥0) := gridStart i + b i s
  let a : ℝ := (1 / 2) / n
  let c : ℝ := ((k.val : ℝ) + 1 / 2) / n
  have hn : 0 < (n : ℝ) := by exact_mod_cast k.isLt.pos
  have hk₀ : leftmost k < k := hk
  have hcont (i : Fin n) : Continuous (signedPath k i (b i)) := by
    change Continuous (fun t => if i < k then b i t else -b i t)
    by_cases h : i < k
    · simpa only [h, ite_true] using hc i
    · simpa only [h, ite_false, Function.comp_def] using
        (continuous_neg.comp (hc i))
  have hbounds (i : Fin n) := initialBand_bounds (hcont i) (hband i)
  have hstart₀ (i : Fin n) : 0 < gridStart i := by unfold gridStart; positivity
  have hstart₁ (i : Fin n) : gridStart i ≤ 1 := by
    apply (div_le_iff₀ hn).2
    simpa using (show (i.val : ℝ) + 1 ≤ n by exact_mod_cast i.isLt)
  have hsplit (i : Fin n) {t : ℝ≥0} (ht : signedPath k i (b i) t < a) :
      if i < k then x i t < c else c < x i t := by
    by_cases h : i < k
    · rw [ite_eq_left h]
      have hi : (i.val : ℝ) + 1 ≤ k.val := by exact_mod_cast h
      have hu : gridStart i + a ≤ c := by
        dsimp [gridStart, a, c]
        rw [← add_div]
        gcongr
      have ht' : b i t < a := by simpa [signedPath, h] using ht
      exact (add_lt_add_right ht' (gridStart i)).trans_le hu
    · rw [ite_eq_right h]
      have hi : (k.val : ℝ) ≤ i.val := by exact_mod_cast le_of_not_gt h
      have hu : c ≤ gridStart i - a := by
        dsimp [gridStart, a, c]
        rw [← sub_div]
        exact (div_le_div_iff_of_pos_right hn).2 (by linarith)
      have ht' : -b i t < a := by simpa [signedPath, h] using ht
      dsimp [x]
      linarith
  have hr (i : Fin n) : r i ≤ i := by
    by_cases h : i < k
    · simpa only [r, cutLeader, h, ite_true] using (show leftmost k ≤ i from Nat.zero_le i.val)
    · simpa only [r, cutLeader, h, ite_false] using (le_of_not_gt h)
  have hsep (i j : Fin n) (hh : r i ≠ r j) (t : ℝ≥0) (ht : t ≤ 1) : x i t ≠ x j t := by
    have hi := hsplit i ((hbounds i).1 t ht)
    have hj := hsplit j ((hbounds j).1 t ht)
    by_cases il : i < k <;> by_cases jl : j < k
    · exact (hh (by simp [r, cutLeader, il, jl])).elim
    · exact (lt_trans (by simpa only [il, ite_true] using hi)
        (by simpa only [jl, ite_false] using hj)).ne
    · exact (lt_trans (by simpa only [jl, ite_true] using hj)
        (by simpa only [il, ite_false] using hi)).ne'
    · exact (hh (by simp [r, cutLeader, il, jl])).elim
  have hanchors (t : ℝ≥0) (ht : t ∈ Icc 1 (1 + T)) :
      x (leftmost k) t < c ∧ c < x k t := by
    have hbound (i : Fin n) (hi : i = leftmost k ∨ i = k) :
        signedPath k i (b i) t < a := by
      have hsc : Continuous (shiftPath (signedPath k i (b i))) :=
        ((hcont i).comp (continuous_const.add continuous_id)).sub continuous_const
      have hs : t - 1 ≤ T := tsub_le_iff_right.mpr (by simpa [add_comm] using ht.2)
      have hh := belowBarrier_le hsc (hshift i hi) hs
      have hval := (hbounds i).2.1
      dsimp [shiftPath] at hh
      rw [add_tsub_cancel_of_le ht.1] at hh
      linarith
    exact ⟨by simpa only [hk₀, ite_true] using hsplit (leftmost k) (hbound _ (.inl rfl)),
      by simpa only [lt_irrefl, ite_false] using hsplit k (hbound _ (.inr rfl))⟩
  have hrep (i j : Fin n) (hh : r i ≠ r j) (t : ℝ≥0) (ht : t ∈ Icc 1 (1 + T)) :
      x (r i) t ≠ x (r j) t := by
    obtain ⟨hL, hR⟩ := hanchors t ht
    by_cases il : i < k <;> by_cases jl : j < k
    · exact (hh (by simp [r, cutLeader, il, jl])).elim
    · simpa [r, cutLeader, il, jl] using (hL.trans hR).ne
    · simpa [r, cutLeader, il, jl] using (hL.trans hR).ne'
    · exact (hh (by simp [r, cutLeader, il, jl])).elim
  have hhit (i : Fin n) (hi : r i ≠ i) : ∃ s ≤ 1, x i s = x (r i) s := by
    have hlt : r i < i := lt_of_le_of_ne (hr i) hi
    have hgrid : gridStart (r i) < gridStart i := by
      dsimp [gridStart]
      have hl : ((r i).val : ℝ) < i.val := by exact_mod_cast (show (r i).val < i.val from hlt)
      exact div_lt_div_of_pos_right (by linarith) hn
    have hstart : 0 ≤ x i 0 - x (r i) 0 := by simp only [x, h0, add_zero]; linarith
    have hend : x i 1 - x (r i) 1 ≤ 0 := by
      have hupper := hstart₁ i
      have hlower := hstart₀ (r i)
      by_cases il : i < k
      · have he : r i = leftmost k := ite_eq_left il
        have hne : i ≠ leftmost k := fun h => hi (he.trans h.symm)
        have hfar := (hbounds i).2.2
        have hnear := (hbounds (leftmost k)).2.2
        simp [farBand, signedPath, il, hne] at hfar
        simp [farBand, signedPath, hk₀] at hnear
        simp only [x, he] at hlower ⊢
        linarith
      · have he : r i = k := ite_eq_right il
        have hne : i ≠ k := fun h => hi (he.trans h.symm)
        have hnear := (hbounds i).2.2
        have hfar := (hbounds k).2.2
        simp [farBand, signedPath, il, hne] at hnear
        simp [farBand, signedPath] at hfar
        simp only [x, he] at hlower ⊢
        linarith
    have hcx (j : Fin n) : Continuous (x j) := continuous_const.add (hc j)
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc' zero_le
      ((hcx i).sub (hcx (r i))).continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨hend, hstart⟩)
    exact ⟨s, hs.2, sub_eq_zero.mp he⟩
  intro t ht
  have hco := coalesce_two_groups x r hr (fun i => continuous_const.add (hc i)) hsep hrep hhit
  have hpaths (i : Fin n) : gridPaths .line b i t = x (r i) t := hco i t ht
  have hfiber (i j : Fin n) : gridPaths .line b j t = gridPaths .line b i t ↔ r j = r i := by
    rw [hpaths, hpaths]
    exact ⟨fun h => by_contra fun hn => hrep j i hn t ht h, fun h => congrArg (fun l => x l t) h⟩
  have hleft (i : Fin n) : i < k ↔ i ∈ run .line n 0 k.val := by
    change i.val < k.val ↔ _
    simp [run, k.isLt.le]
  have hright (i : Fin n) : ¬ i < k ↔ i ∈ run .line n k.val (n - k.val) := by
    have he : k.val + (n - k.val) = n := Nat.add_sub_of_le k.isLt.le
    change ¬ i.val < k.val ↔ _
    simp [run, he]
  have hne : leftmost k ≠ k := hk₀.ne
  refine ⟨⟨leftmost k, (hleft _).mp hk₀, fun i => ?_⟩, ⟨k, (hright _).mp (lt_irrefl _),
    fun i => ?_⟩⟩
  · rw [hfiber, ← hleft]
    by_cases h : i < k <;> simp [r, cutLeader, h, hk₀, hne.symm]
  · rw [hfiber, ← hright]
    by_cases h : i < k <;> simp [r, cutLeader, h, hne]

-- Each successful event pays for a disjoint interval of elapsed time.
private lemma lintegral_top_of_intervals (A : Ω → Set ℝ) (E : ℕ → Set Ω) (l u : ℕ → ℝ)
    (hE : ∀ j, NullMeasurableSet (E j) P)
    (hdis : Pairwise (fun i j => Disjoint (Ioc (l i) (u i)) (Ioc (l j) (u j))))
    (hsub : ∀ᵐ ω ∂P, ∀ j, ω ∈ E j → Ioc (l j) (u j) ⊆ A ω)
    {c : ℝ≥0∞} (hc : c ≠ 0) (hmass : ∀ j, c ≤ ENNReal.ofReal (u j - l j) * P (E j)) :
    ∫⁻ ω, volume (A ω) ∂P = ⊤ := by
  classical
  let f (j : ℕ) := (E j).indicator (fun _ => ENNReal.ofReal (u j - l j))
  have hf (j : ℕ) : AEMeasurable (f j) P := aemeasurable_const.indicator₀ (hE j)
  have hsum : ∀ᵐ ω ∂P, (∑' j, f j ω) ≤ volume (A ω) := hsub.mono fun ω hω => by
    let J (j : ℕ) : Set ℝ := if ω ∈ E j then Ioc (l j) (u j) else ∅
    have hJ (j : ℕ) : J j ⊆ Ioc (l j) (u j) := by
      by_cases h : ω ∈ E j <;> simp [J, h]
    have hmeasure (j : ℕ) : volume (J j) = f j ω := by
      by_cases h : ω ∈ E j <;> simp [J, f, h, Real.volume_Ioc]
    have hmeas (j : ℕ) : MeasurableSet (J j) := by
      by_cases h : ω ∈ E j <;> simp [J, h, measurableSet_Ioc]
    simp_rw [← hmeasure]
    rw [← measure_iUnion (fun i j hij => (hdis hij).mono (hJ i) (hJ j)) hmeas]
    exact measure_mono (iUnion_subset fun j => by
      by_cases h : ω ∈ E j
      · simpa only [J, ite_eq_left h] using hω j h
      · simp [J, h])
  apply top_unique
  calc
    ⊤ = ∑' _ : ℕ, c := (ENNReal.tsum_const_eq_top_of_ne_zero hc).symm
    _ ≤ ∑' j, ∫⁻ ω, f j ω ∂P := tsum_le_tsum fun j => by
      rw [lintegral_indicator_const₀ (hE j)]
      exact hmass j
    _ = ∫⁻ ω, ∑' j, f j ω ∂P := (lintegral_tsum hf).symm
    _ ≤ _ := lintegral_mono_ae hsum

-- On each event the two runs are separate blocks throughout the specified time interval.
-- The event has a probability bounded below by a positive constant times the reciprocal horizon.
private lemma cut_events {n : ℕ} [IsProbabilityMeasure P] (D : Drivers n P)
    (k : Fin n) (hk : 0 < k.val) (T : ℕ → ℝ≥0) (hT : ∀ j, 1 ≤ T j) :
    ∃ (E : ℕ → Set Ω) (C : ℝ≥0∞), C ≠ 0 ∧
      (∀ j, NullMeasurableSet (E j) P) ∧
      (∀ j, C ≤ ENNReal.ofReal ((T j : ℝ) / 2) * P (E j)) ∧
      ∀ᵐ ω ∂P, ∀ j, ω ∈ E j → ∀ t ∈ Icc 1 (1 + T j),
        IsBlock (fun i => D.paths .line ω i t) (run .line n 0 k.val) ∧
          IsBlock (fun i => D.paths .line ω i t) (run .line n k.val (n - k.val)) := by
  classical
  let a : ℝ := (1 / 2) / n
  have ha : 0 < a := by
    have hn := k.isLt.pos
    dsimp [a]
    positivity
  let B (i : Fin n) (t : ℝ≥0) (ω : Ω) := signedPath k i (fun s => D.noise i s ω) t
  let X (i : Fin n) (ω : Ω) (t : ℝ≥0) := B i t ω
  have hB (i : Fin n) : IsBrownianReal (B i) P := by
    have he (t : ℝ≥0) (ω : Ω) : B i t ω =
        if i < k then D.noise i t ω else -D.noise i t ω := rfl
    by_cases hi : i < k
    · convert D.brownian i using 1
      funext t ω
      rw [he, ite_eq_left hi]
    · convert (D.brownian i).neg using 1
      funext t ω
      rw [he, ite_eq_right hi, Pi.neg_apply, Pi.neg_apply]
  have hX : iIndepFun X P := D.independent.comp (signedPath k) fun i => by
    apply Measurable.of_eval
    intro t
    change Measurable fun f : ℝ≥0 → ℝ => if i < k then f t else -f t
    by_cases hi : i < k
    · simpa only [hi, ite_true] using (measurable_pi_apply t (X := fun _ => ℝ))
    · simpa only [hi, ite_false, Function.comp_def] using
        (measurable_neg.comp (measurable_pi_apply t (X := fun _ => ℝ)))
  obtain ⟨K, hK⟩ := measure_initial_bands hB (leftmost k) ha
  let I (i : Fin n) := initialBand a K (farBand k i)
  let p (i : Fin n) := P (X i ⁻¹' I i)
  have hp (i : Fin n) : p i ≠ 0 := by
    cases h : farBand k i
    · exact ne_of_gt (by simpa only [p, I, h, initialBand, Bool.false_eq_true, ite_false]
        using (hK i).1)
    · exact ne_of_gt (by simpa only [p, I, h, initialBand, ite_true] using (hK i).2)
  have hTpos (j : ℕ) : 0 < (T j : ℝ) := by exact_mod_cast zero_lt_one.trans_le (hT j)
  let F (j : ℕ) (i : Fin n) :=
    if i = leftmost k ∨ i = k then I i ∩ shiftPath ⁻¹' belowBarrier (T j) a 0 else I i
  let E (j : ℕ) := ⋂ i, X i ⁻¹' F j i
  let q (j : ℕ) := gaussianReal 0 (T j) (Ioc (-2 * a) 0)
  have hF (j : ℕ) (i : Fin n) : MeasurableSet (F j i) := by
    by_cases h : i = leftmost k ∨ i = k
    · simpa only [F, h, ite_true] using (measurable_initialBand a K (farBand k i)).inter
        (measurable_shiftPath (measurable_belowBarrier (T j) a 0))
    · simpa only [F, h, ite_false] using measurable_initialBand a K (farBand k i)
  have hE (j : ℕ) : NullMeasurableSet (E j) P := by
    apply NullMeasurableSet.iInter
    intro i
    have hi : NullMeasurableSet (X i ⁻¹' I i) P := by
      cases h : farBand k i
      · simpa only [I, h, initialBand, Bool.false_eq_true, ite_false, preimage_sdiff] using
          (nullMeasurable_belowBarrier (hB i) 1 a 0).diff
            (nullMeasurable_belowBarrier (hB i) 1 a (-(K : ℝ)))
      · simpa only [I, h, initialBand, ite_true] using
          nullMeasurable_belowBarrier (hB i) 1 a (-(K : ℝ) - 2)
    by_cases h : i = leftmost k ∨ i = k
    · simp only [F, h, ite_true, preimage_inter]
      refine hi.inter ?_
      change NullMeasurableSet ((fun ω s => B i (1 + s) ω - B i 1 ω) ⁻¹'
        belowBarrier (T j) a 0) P
      exact nullMeasurable_belowBarrier ((hB i).shift 1) (T j) a 0
    · simpa only [F, h, ite_false] using hi
  have hmass (j : ℕ) : P (E j) = (∏ i, p i) * q j * q j := by
    have hne : leftmost k ≠ k := (show leftmost k < k from hk).ne
    have he (i : Fin n) : P (X i ⁻¹' F j i) =
        p i * (if i = leftmost k then q j else 1) * (if i = k then q j else 1) := by
      have hs := measure_initial_and_shift (hB i) a K (farBand k i) (T j)
      have hq : P ((fun ω s => B i (1 + s) ω - B i 1 ω) ⁻¹' belowBarrier (T j) a 0) = q j := by
        simpa only [q, zero_sub, neg_mul] using
          measure_belowBarrier ((hB i).shift 1) (zero_lt_one.trans_le (hT j)) ha ha.le
      rw [hq] at hs
      by_cases hL : i = leftmost k
      · simpa only [F, I, p, hL, true_or, ite_true, hne, ite_false, mul_one] using hs
      · by_cases hR : i = k
        · simpa only [F, I, p, hL, hR, hne.symm, false_or, ite_true, ite_false, mul_one] using hs
        · simp [F, p, hL, hR]
    have hind := hX.measure_inter_preimage_eq_mul Finset.univ (fun i _ => hF j i)
    simp only [Finset.mem_univ, iInter_true] at hind
    rw [show P (E j) = _ from hind]
    simp_rw [he, Finset.prod_mul_distrib, Fintype.prod_ite_eq']
  obtain ⟨c, hc, hq⟩ := gaussian_barrier_lower ha
  let C : ℝ≥0∞ := (∏ i, p i) * ENNReal.ofReal (c ^ 2 / 2)
  have hC : C ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => hp i))
    (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity)))
  have hpay (j : ℕ) : C ≤ ENNReal.ofReal ((T j : ℝ) / 2) * P (E j) := by
    let d := c / Real.sqrt (T j : ℝ)
    have hd : 0 ≤ d := by dsimp [d]; positivity
    have hs : 0 < Real.sqrt (T j : ℝ) := Real.sqrt_pos.mpr (hTpos j)
    have hsq := Real.sq_sqrt (hTpos j).le
    rw [hmass j]
    calc
      C = ENNReal.ofReal ((T j : ℝ) / 2) *
          ((∏ i, p i) * ENNReal.ofReal d * ENNReal.ofReal d) := by
        rw [show ENNReal.ofReal ((T j : ℝ) / 2) *
            ((∏ i, p i) * ENNReal.ofReal d * ENNReal.ofReal d) =
            (∏ i, p i) * (ENNReal.ofReal ((T j : ℝ) / 2) *
              (ENNReal.ofReal d * ENNReal.ofReal d)) by ac_rfl,
          ← ENNReal.ofReal_mul hd, ← ENNReal.ofReal_mul (by positivity)]
        change (∏ i, p i) * ENNReal.ofReal (c ^ 2 / 2) = _
        have he : (T j : ℝ) / 2 * (d * d) = c ^ 2 / 2 := by
          dsimp [d]
          rw [div_mul_div_comm, ← pow_two, ← pow_two, hsq]
          field_simp
          exact div_self (ne_of_gt (hTpos j))
        rw [he]
      _ ≤ _ := by
        have h : ENNReal.ofReal d ≤ q j := hq (T j) (hT j)
        gcongr
  have hpaths : ∀ᵐ ω ∂P, (∀ i, Continuous (fun t => D.noise i t ω)) ∧
      ∀ i, D.noise i 0 ω = 0 :=
    (ae_all_iff.mpr fun i => (D.brownian i).cont).and
      (ae_all_iff.mpr fun i => (D.brownian i).eval_zero_ae_eq_zero)
  refine ⟨E, C, hC, hE, hpay, hpaths.mono ?_⟩
  intro ω hω j hEω
  obtain ⟨hcω, h0ω⟩ := hω
  have hmem (i : Fin n) : X i ω ∈ F j i := mem_iInter.mp hEω i
  have hi (i : Fin n) : X i ω ∈ I i := by
    by_cases h : i = leftmost k ∨ i = k
    · have hm := hmem i
      simp only [F, h, ite_true] at hm
      exact hm.1
    · simpa only [F, h, ite_false] using hmem i
  have hshift (i : Fin n) (h : i = leftmost k ∨ i = k) :
      shiftPath (X i ω) ∈ belowBarrier (T j) a 0 :=
    (show X i ω ∈ I i ∩ shiftPath ⁻¹' belowBarrier (T j) a 0 by
      simpa only [F, h, ite_true] using hmem i).2
  exact grid_blocks_of_bands k hk (fun i t => D.noise i t ω) hcω h0ω K hi hshift

private lemma cut_means {n : ℕ} [IsProbabilityMeasure P] (D : Drivers n P)
    (k : Fin n) (hk : 0 < k.val) :
    (∫⁻ ω, D.branchLength .line 0 k.val ω ∂P) = ⊤ ∧
      (∫⁻ ω, D.branchLength .line k.val (n - k.val) ω ∂P) = ⊤ := by
  let T (j : ℕ) : ℝ≥0 := 4 ^ j
  let l (j : ℕ) : ℝ := 1 + (T j : ℝ) / 2
  let u (j : ℕ) : ℝ := 1 + (T j : ℝ)
  have hT (j : ℕ) : 1 ≤ T j := one_le_pow₀ (by norm_num)
  have hTpos (j : ℕ) : 0 < (T j : ℝ) := by exact_mod_cast zero_lt_one.trans_le (hT j)
  have hlen (j : ℕ) : u j - l j = (T j : ℝ) / 2 := by dsimp [l, u]; ring
  have hdis : Pairwise (fun i j => Disjoint (Ioc (l i) (u i)) (Ioc (l j) (u j))) := by
    have hstep (i j : ℕ) (hij : i < j) : u i ≤ l j := by
      have ht : T (i + 1) ≤ T j := pow_le_pow_right₀ (by norm_num) hij
      have hmul : (T (i + 1) : ℝ) = (T i : ℝ) * 4 := by simp [T, pow_succ]
      have ht' : (T (i + 1) : ℝ) ≤ T j := by exact_mod_cast ht
      dsimp [u, l]
      linarith [hTpos i]
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact Ioc_disjoint_Ioc_of_le (hstep i j h)
    · exact (Ioc_disjoint_Ioc_of_le (hstep j i h)).symm
  obtain ⟨E, C, hC, hE, hpay, hblocks⟩ := cut_events D k hk T hT
  have mean (A : Finset (Fin n))
      (hA : ∀ᵐ ω ∂P, ∀ j, ω ∈ E j → ∀ t ∈ Icc 1 (1 + T j),
        IsBlock (fun i => D.paths .line ω i t) A) :
      ∫⁻ ω, occupation (D.paths .line ω) A ∂P = ⊤ := by
    unfold occupation
    apply lintegral_top_of_intervals _ E l u hE hdis _ hC (fun j => by rw [hlen]; exact hpay j)
    filter_upwards [hA] with ω hω j hj s hs
    have hl : 1 ≤ s := by
      have h := hs.1
      dsimp [l] at h
      linarith [hTpos j]
    have h0 : 0 ≤ s := by linarith
    refine ⟨h0, hω j hj s.toNNReal ⟨?_, ?_⟩⟩
    · rw [← NNReal.coe_le_coe, Real.toNNReal_of_nonneg h0, NNReal.coe_one]
      exact hl
    · rw [← NNReal.coe_le_coe, Real.toNNReal_of_nonneg h0, NNReal.coe_add, NNReal.coe_one]
      exact hs.2
  constructor
  · simp only [Drivers.branchLength, hk, k.isLt, and_self, ite_true]
    exact mean _ (hblocks.mono fun _ h j hj t ht => (h j hj t ht).1)
  · have hpos : 0 < n - k.val := by omega
    have hproper : n - k.val < n := by omega
    simp only [Drivers.branchLength, hpos, hproper, and_self, ite_true]
    exact mean _ (hblocks.mono fun _ h j hj t ht => (h j hj t ht).2)

end Helpers

/-- Each end run has infinite mean on the line (§1.3, after Proposition 1.1), including
when `m=n-1` and there are no interior starts. No such assertion is made for the circle. -/
public theorem edge_branch_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n m : ℕ} (D : Drivers n P) (hm : 0 < m) (hmn : m < n) :
    (∫⁻ ω, D.branchLength .line 0 m ω ∂P) = ⊤ ∧
      (∫⁻ ω, D.branchLength .line (n - m) m ω ∂P) = ⊤ := by
  refine ⟨(cut_means D ⟨m, hmn⟩ hm).1, ?_⟩
  have hpos : 0 < n - m := by omega
  have hlt : n - m < n := by omega
  have he : n - (n - m) = m := by omega
  have h := (cut_means D ⟨n - m, hlt⟩ hpos).2
  change (∫⁻ ω, D.branchLength .line (n - m) (n - (n - m)) ω ∂P) = ⊤ at h
  rwa [he] at h

end ProbabilityTheory.CoalescingBrownian
