/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.InteractingTrajectories.RenewalKinks
import Domains.Biology.PopulationGenetics.InteractingTrajectories.Resident
import MathlibExt.Probability.Distributions.CompetingExponentialClocks
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Linarith

/-! # Tests of the Poissonian renewal kink rate -/

namespace DomainsTest.Biology.PopulationGenetics.InteractingTrajectories

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped NNReal ENNReal Topology
open Domains.Biology.PopulationGenetics.InteractingTrajectories
open WantedExt.Biology.PoissonianInteractingTrajectoriesWanted

variable {t a : ℕ → ℝ} {s : ℝ}

private lemma line_one (t a : ℕ → ℝ) : line t a 1 = ⟨t 1, 0, a 1⟩ := by
  simpa [env_zero, envSlope_zero, line_zero, Line.eval] using line_succ t a 0

-- For the two-line system the old line has height zero just when the new line
-- has climbed two units. It is then the unique line on the envelope.
private lemma renewal_one_iff (ht : IsOrderedInput 1 t a) (hs : 0 < s) :
    IsRenewalAt 1 t a 0 s ↔ t 1 + 2 / a 1 ≤ s := by
  let L := line t a
  let z := a 1 * (s - t 1)
  have henv : env L 1 s = max 1 z := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, env_succ, env_zero]
    simp [L, z, line_zero, line_one, Line.eval]
  have hg : t 1 + 2 / a 1 ≤ s ↔ 2 ≤ z := by
    unfold z; rw [mul_comm, ← div_le_iff₀ (ht.2.2 1 le_rfl le_rfl)]
    constructor <;> intro h <;> linarith
  have hh : height 1 t a 0 s = 0 ↔ 2 ≤ z := by
    rw [height_eq_clHeight ht (by decide) hs.le, clHeight]
    change (if s < birth t 0 then 0 else max 0 ((L 0).eval s - env L 1 s + 1)) = 0 ↔ _
    rw [henv, show (L 0).eval s = 1 by simp [L, line_zero, Line.eval]]
    simp only [birth, ite_true, ite_eq_right hs.not_gt]
    constructor
    · intro h
      have hx := le_max_right (0 : ℝ) (1 - max 1 z + 1)
      rcases max_cases 1 z with hl | hl <;> linarith [hl.1]
    · intro h; rw [max_eq_right (by linarith : 1 ≤ z)]; exact max_eq_left (by linarith)
  rw [hg]; constructor
  · intro h; exact hh.mp (h.2 0 (by decide) h.1.symm)
  · intro h
    have hn : residentType 1 t a s ≠ 0 := by
      rw [residentType_eq_topIndex ht hs]
      intro he
      have htop := (mem_tops.mp (topIndex_mem L 1 s).1).2
      rw [he, henv, max_eq_right (by linarith : 1 ≤ z)] at htop
      have hz : (L 0).eval s = 1 := by simp [L, line_zero, Line.eval]
      linarith
    have hone : residentType 1 t a s = 1 := by
      have := topIndex_le (line t a) 1 s
      rw [residentType_eq_topIndex ht hs] at hn ⊢; omega
    refine ⟨hn, fun i hi hne => ?_⟩
    rw [hone] at hne; obtain rfl : i = 0 := by omega
    exact hh.mpr h

variable {Ω : Type*} {G A : ℕ → Ω → ℝ} {ω : Ω}

private lemma ordered_one (ht : 0 ≤ t 1) (ha : 0 < a 1) : IsOrderedInput 1 t a := by
  refine ⟨fun _ => ht, fun i j hi hij hj => ?_, fun i hi hi' => ?_⟩
  · omega
  · simpa [show i = 1 by omega] using ha

private lemma renewal_first_of_long_gap (hg : ∀ i, 0 < G i ω) (ha : 0 < A 1 ω)
    (hgap : 2 / A 1 ω < G 1 ω) : pitRenewalTime G A 1 ω = pitBirth G ω 1 + 2 / A 1 ω := by
  let b := pitBirth G ω 1
  let e := b + 2 / A 1 ω
  have hb : 0 < b := by simpa [b, pitBirth, PoissonProcess.arrivalTime] using hg 0
  have hbe : b < e := lt_add_of_pos_right _ (div_pos (by norm_num) ha)
  have hnext : e < pitBirth G ω 2 := by
    change b + 2 / A 1 ω < PoissonProcess.arrivalTime G (1 + 1) ω
    rw [PoissonProcess.arrivalTime_succ]; exact add_lt_add_right hgap b
  have ht := ordered_one (t := pitBirth G ω) (a := fun i => A i ω) hb.le ha
  have hiff {s : ℝ} (hs : 0 < s) (hse : s ≤ e) :
      IsRenewalAt (pitCount G s ω) (pitBirth G ω) (fun i => A i ω) 0 s ↔ e ≤ s := by
    unfold pitCount
    rcases lt_or_ge s b with h | h
    · rw [PoissonProcess.count_of_gap G s.toNNReal ω (fun i => (hg i).le) 0 (by
        rw [Real.coe_toNNReal s hs.le, PoissonProcess.arrivalTime_zero]; exact ⟨hs.le, h⟩)]
      refine iff_of_false (fun hr => ?_) (not_le.mpr (h.trans hbe))
      have ht0 : IsOrderedInput 0 (pitBirth G ω) (fun i => A i ω) := by
        refine ⟨fun h => ?_, fun _ _ _ _ _ => ?_, fun _ _ _ => ?_⟩ <;> omega
      have he := topIndex_le (line (pitBirth G ω) (fun i => A i ω)) 0 s
      exact hr.1 ((residentType_eq_topIndex ht0 hs).trans (Nat.eq_zero_of_le_zero he))
    · rw [PoissonProcess.count_of_gap G s.toNNReal ω (fun i => (hg i).le) 1 (by
        rw [Real.coe_toNNReal s hs.le]; exact ⟨h, hse.trans_lt hnext⟩)]
      exact renewal_one_iff ht hs
  simp only [pitRenewalTime, residentType, le_refl, ite_true] at ⊢
  apply IsLeast.csInf_eq
  refine ⟨⟨hb.trans hbe, (hiff (hb.trans hbe) le_rfl).mpr le_rfl⟩, ?_⟩
  rintro s ⟨hs, h⟩
  by_contra! hlt
  exact hlt.not_ge ((hiff hs hlt.le).mp h)

-- In the two-line envelope the arriving trajectory reaches height one after 1/a.
private lemma first_at_one (ht : IsOrderedInput 1 t a) {s : ℝ} (hs : 0 ≤ s) :
    height 1 t a 1 s = 1 ↔ t 1 + 1 / a 1 ≤ s := by
  have ha := ht.2.2 1 le_rfl le_rfl
  rw [height_eq_clHeight ht (i := 1) le_rfl hs, clHeight]
  simp only [birth, one_ne_zero, ite_false]
  split_ifs with h
  · have hx : s < t 1 + 1 / a 1 := h.trans (lt_add_of_pos_right _ (div_pos zero_lt_one ha))
    exact iff_of_false zero_ne_one hx.not_ge
  · rw [show (1 : ℕ) = 0 + 1 from rfl, env_succ, env_zero]
    simp only [line_zero, line_one, Line.eval, zero_mul, add_zero, zero_add]
    have hiff : 1 ≤ a 1 * (s - t 1) ↔ t 1 + 1 / a 1 ≤ s := by
      rw [mul_comm, ← div_le_iff₀ ha]
      constructor <;> intro h <;> linarith
    rw [← hiff]
    rcases le_total 1 (a 1 * (s - t 1)) with h | h
    · simp [h]
    · rw [max_eq_left h]
      constructor
      · intro hh
        rcases max_cases 0 (a 1 * (s - t 1) - 1 + 1) with hh' | hh' <;> linarith [hh'.1]
      · intro hh
        rw [le_antisymm h hh]
        norm_num

private lemma change_single_birth (ht : IsOrderedInput 1 t a) (s : ℝ) :
    IsResidentChangeTime 1 t a s ↔ s = t 1 + 1 / a 1 := by
  let u := t 1 + 1 / a 1
  have hu : 0 < u := add_pos_of_nonneg_of_pos (ht.1 le_rfl)
    (div_pos zero_lt_one (ht.2.2 1 le_rfl le_rfl))
  constructor
  · intro h
    have hs := (((continuedLines_representation ht).2.1 s).mp h).1
    obtain ⟨i, hi, hi', hh, d, hd, hlt⟩ := h
    obtain rfl : i = 1 := by omega
    have hus := (first_at_one ht hs.le).mp hh
    apply le_antisymm _ hus
    by_contra! hsu
    obtain ⟨v, h₁, h₂⟩ := exists_between (max_lt (show u < s from hsu) (sub_lt_self s hd))
    have hbefore := hlt v ⟨(le_max_right _ _).trans_lt h₁, h₂⟩
    have huv : u ≤ v := (le_max_left _ _).trans h₁.le
    exact hbefore.ne ((first_at_one ht (hu.le.trans huv)).mpr huv)
  · rintro rfl
    refine ⟨1, le_rfl, le_rfl, (first_at_one ht hu.le).mpr le_rfl, u, hu, fun v hv => ?_⟩
    have hv0 : 0 ≤ v := by have := hv.1; change u - u < v at this; linarith
    have hne := mt (first_at_one ht hv0).mp hv.2.not_ge
    apply lt_of_le_of_ne _ hne
    rw [height_eq_clHeight ht le_rfl hv0, clHeight]
    split_ifs
    · norm_num
    · exact max_le zero_le_one (by linarith [eval_le_env (line t a) (le_refl 1) v])

private lemma kinks_single_birth (ht : IsOrderedInput 1 t a) {T : ℝ}
    (hT : t 1 + 1 / a 1 ≤ T) : kinksUpTo 1 t a T = 2 := by
  classical
  let u := t 1 + 1 / a 1
  have ha := ht.2.2 1 le_rfl le_rfl
  have hu : 0 < u := add_pos_of_nonneg_of_pos (ht.1 le_rfl) (div_pos zero_lt_one ha)
  have hchange := (change_single_birth ht u).mpr rfl
  have hscaled : a 1 * (u - t 1) = 1 := by simp [u, ha.ne']
  have henv : env (line t a) 1 u = 1 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, env_succ, env_zero]
    simp [line_zero, line_one, Line.eval, hscaled]
  have hh (i : ℕ) (hi : i ≤ 1) : height 1 t a i u = 1 := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rw [height_eq_clHeight ht (by decide) hu.le]
      simp [clHeight, birth, hu.le.not_gt, line_zero, Line.eval, henv]
    · exact (first_at_one ht hu.le).mpr le_rfl
  have he : {s | IsResidentChangeTime 1 t a s ∧ s ≤ T} = {u} := by
    ext s
    change (IsResidentChangeTime 1 t a s ∧ s ≤ T) ↔ s = u
    rw [change_single_birth ht]
    exact ⟨And.left, fun h => ⟨h, h ▸ hT⟩⟩
  unfold kinksUpTo
  change ∑ᶠ s ∈ {s | IsResidentChangeTime 1 t a s ∧ s ≤ T}, _ = _
  rw [he, finsum_mem_singleton, filter_true_of_mem]
  · rfl
  · intro i hi
    have hl : i ≤ 1 := Nat.le_of_lt_succ (mem_range.mp hi)
    have hp : 0 < height 1 t a i u := (hh i hl).symm ▸ zero_lt_one
    exact ⟨hp, leftSlope_ne_slope ht hchange hl hp⟩

private lemma cycle_of_long_second_gap (hg : ∀ i, 0 < G i ω) (ha : 0 < A 1 ω)
    (hgap : 2 / A 1 ω < G 1 ω) : pitCycle G A 0 ω = (G 0 ω + 2 / A 1 ω, 2) := by
  have hb : pitBirth G ω 1 = G 0 ω := by simp [pitBirth, PoissonProcess.arrivalTime]
  have he := renewal_first_of_long_gap hg ha hgap
  let e := pitBirth G ω 1 + 2 / A 1 ω
  have hbe : pitBirth G ω 1 ≤ e := le_add_of_nonneg_right (div_nonneg (by norm_num) ha.le)
  have he0 : 0 ≤ e := ((hb.trans_gt (hg 0)).le).trans hbe
  have hc : pitCount G e ω = 1 := by
    apply PoissonProcess.count_of_gap G e.toNNReal ω (fun i => (hg i).le) 1
    rw [Real.coe_toNNReal e he0]
    exact ⟨hbe, by simpa only [e, pitBirth, PoissonProcess.arrivalTime_succ] using
      add_lt_add_right hgap (pitBirth G ω 1)⟩
  have hk : pitKinks G A e ω = 2 := by
    rw [pitKinks, hc]
    apply kinks_single_birth (ordered_one ((hb.trans_gt (hg 0)).le) ha)
    exact add_le_add_right (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) ha.le) _
  have hzero : pitCount G 0 ω = 0 := by
    rw [pitCount, Real.toNNReal_zero]
    apply PoissonProcess.count_of_gap G 0 ω (fun i => (hg i).le) 0
    exact ⟨(PoissonProcess.arrivalTime_zero _ _).le, hb.trans_gt (hg 0)⟩
  have hkzero : pitKinks G A 0 ω = 0 := by
    simp [pitKinks, hzero, kinksUpTo, IsResidentChangeTime]
  change (_ - 0, _ - (pitKinks G A 0 ω : ℝ)) = _
  rw [he, hkzero, show pitKinks G A (pitBirth G ω 1 + 2 / A 1 ω) ω = 2 from hk, hb]
  simp

-- Rate-one exponential coordinates and unit slopes: the one-birth cycle occurs
-- with probability exp(-2), with the crossing and extinction one time unit apart.
private lemma unit_slope_witness :
    let P := Measure.infinitePi (fun _ : ℕ => expMeasure 1)
    let G := fun (i : ℕ) (ω : ℕ → ℝ) => ω i
    let A := fun (_ : ℕ) (_ : ℕ → ℝ) => (1 : ℝ)
    P.real {ω | 2 < G 1 ω} = Real.exp (-2) ∧ ∀ᵐ ω ∂P, 2 < G 1 ω →
      pitCycle G A 0 ω = (G 0 ω + 2, 2) := by
  dsimp only
  have hexp := isProbabilityMeasure_expMeasure (show (0 : ℝ) < 1 by norm_num)
  have hl (i : ℕ) : HasLaw (fun ω : ℕ → ℝ => ω i) (expMeasure 1)
      (Measure.infinitePi (fun _ : ℕ => expMeasure 1)) :=
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  constructor
  · rw [(hl 1).measureReal_eq (p := fun x => 2 < x) measurableSet_Ioi]
    change (expMeasure 1).real (Set.Ioi 2) = _
    simpa only [one_mul] using
      expMeasure_real_Ioi_of_nonneg (r := 1) (x := 2) (by norm_num) (by norm_num)
  · filter_upwards [PoissonProcess.ae_interarrival_pos (r := 1) (by norm_num) hl] with ω hg
    intro h
    simpa only [div_one] using cycle_of_long_second_gap (A := fun _ _ => (1 : ℝ)) hg (by norm_num)
      (by simpa only [div_one] using h)

-- Instantiate the public theorem with exponential coordinates and deterministic unit marks.
example :
    let P := Measure.infinitePi (fun _ : ℕ => expMeasure 1)
    let G := fun (i : ℕ) (ω : ℕ → ℝ) => ω i
    let A := fun (_ : ℕ) (_ : ℕ → ℝ) => (1 : ℝ)
    iIndepFun (pitCycle G A) P ∧
      ∀ᵐ ω ∂P, Tendsto (fun T => (pitKinks G A T ω : ℝ) / T) atTop
        (𝓝 ((∫ w, (pitKinks G A (pitRenewalTime G A 1 w) w : ℝ) ∂P) /
          ∫ w, pitRenewalTime G A 1 w ∂P)) := by
  let P := Measure.infinitePi (fun _ : ℕ => expMeasure 1)
  let G (i : ℕ) (ω : ℕ → ℝ) := ω i
  let A (_ : ℕ) (_ : ℕ → ℝ) := (1 : ℝ)
  have hexp := isProbabilityMeasure_expMeasure (show (0 : ℝ) < 1 by norm_num)
  have hg (i : ℕ) : HasLaw (G i) (expMeasure 1) P :=
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have hi : iIndepFun G P := iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  have ha (i : ℕ) : HasLaw (A i) (.dirac (1 : ℝ)) P :=
    ⟨aemeasurable_const, by simp [A, P, Measure.map_const]⟩
  have har : iIndepFun A P := hi.comp (fun _ _ => (1 : ℝ)) (fun _ => measurable_const)
  have hind : IndepFun (fun ω i => G i ω) (fun ω i => A i ω) P :=
    indepFun_const_right (fun ω i => G i ω) (fun _ : ℕ => (1 : ℝ))
  have h := pit_kinks_div_tendsto P (r := 1) (by norm_num) (.dirac (1 : ℝ))
    (by simp [Measure.dirac_apply' _ measurableSet_Iic]) G A hg hi ha har hind
  exact ⟨h.1, h.2.2.2.2.2.2⟩

end DomainsTest.Biology.PopulationGenetics.InteractingTrajectories
