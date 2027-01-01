/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.Contiguity
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Le Cam's first lemma on varying sample spaces

The likelihood ratios describe only the absolutely continuous parts. Truncating a ratio and
integrating gives the optimal weighted sum of the two testing errors, with the singular part
included in the rejection region. This same quantity can be read under either measure.
-/

public section
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction
open MathlibExt.Probability.Statistics.Contiguity (IsContiguous)
namespace WantedExt.Probability.LeCamFirstLemmaWanted

private noncomputable def ratio {S : Type*} [MeasurableSpace S] (Q P : Measure S) (x : S) : ℝ≥0 :=
  (Q.rnDeriv P x).toNNReal

private lemma ratio_meas {S : Type*} [MeasurableSpace S] (Q P : Measure S) :
    Measurable (ratio Q P) :=
  (Measure.measurable_rnDeriv Q P).ennreal_toNNReal

private noncomputable def overlap {S : Type*} [MeasurableSpace S] (Q P : Measure S) (u v : ℝ) :=
  ∫ x, min (u * (ratio Q P x : ℝ)) v ∂P

section Testing
variable {S : Type*} [MeasurableSpace S] (Q P : Measure S)
  [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
-- Minimize the total testing error, using the density only off its singular support.
private lemma test_min {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    IsLeast {r : ℝ | ∃ A : Set S,
      MeasurableSet A ∧ r = v * P.real A + u * Q.real Aᶜ} (overlap Q P u v) := by
  let f (x : S) : ℝ := (Q.rnDeriv P x).toReal
  let g (x : S) := min (u * f x) v
  have fm : Measurable f := (Measure.measurable_rnDeriv Q P).ennreal_toReal
  have fi : Integrable f P := Measure.integrable_toReal_rnDeriv
  have f0 x : 0 ≤ f x := ENNReal.toReal_nonneg
  have gi : Integrable g P := (integrable_const v).mono'
    ((measurable_const.mul fm).min measurable_const).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (le_min (mul_nonneg hu (f0 x)) hv)]
      exact min_le_right ..)
  change IsLeast _ (∫ x, g x ∂P)
  constructor
  · obtain ⟨s, sm, sz, pz⟩ := Q.mutuallySingular_singularPart P
    let A := sᶜ ∪ {x | v < u * f x}
    have am : MeasurableSet A := sm.compl.union (measurableSet_lt measurable_const
      (measurable_const.mul fm))
    refine ⟨A, am, ?_⟩; rw [← integral_add_compl am gi]
    have high : ∫ x in A, g x ∂P = ∫ _ in A, v ∂P := by
      apply setIntegral_congr_ae am
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp pz] with x hx ha
      exact min_eq_right (le_of_lt (ha.resolve_left hx))
    have low : ∫ x in Aᶜ, g x ∂P = ∫ x in Aᶜ, u * f x ∂P := by
      apply setIntegral_congr_fun am.compl
      intro x hx
      apply min_eq_left
      exact le_of_not_gt fun h ↦ hx (Or.inr h)
    have ss : (Q.singularPart P) Aᶜ = 0 := measure_mono_null (fun x hx ↦ not_not.mp fun h ↦
      hx (Or.inl h)) sz
    have ac : Q.real Aᶜ = (P.withDensity (Q.rnDeriv P)).real Aᶜ := by
      conv_lhs => rw [Q.haveLebesgueDecomposition_add P]
      rw [measureReal_add_apply, measureReal_def (Q.singularPart P), ss, ENNReal.toReal_zero,
        zero_add]
    rw [high, low, setIntegral_const, smul_eq_mul, integral_const_mul, ac]
    rw [mul_comm (P.real A)]
    congr 2
    exact Measure.setIntegral_toReal_rnDeriv_eq_withDensity' am.compl
  · rintro _ ⟨A, am, rfl⟩; rw [← integral_add_compl am gi]
    apply add_le_add
    · calc
        _ ≤ ∫ _ in A, v ∂P := setIntegral_mono_on gi.integrableOn integrableOn_const am
          fun _ _ ↦ min_le_right ..
        _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    · calc
        _ ≤ ∫ x in Aᶜ, u * f x ∂P := setIntegral_mono_on gi.integrableOn
          (fi.const_mul u).integrableOn am.compl fun _ _ ↦ min_le_left ..
        _ ≤ _ := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left
            (Measure.setIntegral_toReal_rnDeriv_le (measure_ne_top Q _)) hu

private lemma overlap_swap {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : overlap Q P u v =
    overlap P Q v u := by
  have one := test_min Q P hu hv; have two := test_min P Q hv hu
  apply one.unique
  convert two using 1
  ext r
  constructor <;> rintro ⟨A, hA, e⟩ <;> refine ⟨Aᶜ, hA.compl, ?_⟩ <;> simpa only [compl_compl,
    add_comm] using e
end Testing

private def Events {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (Q P :
    (n : ℕ) → Measure (Ω n)) : Prop :=
  ∀ A : (n : ℕ) → Set (Ω n), (∀ n, MeasurableSet (A n)) →
    Tendsto (fun n ↦ (P n).real (A n)) atTop (𝓝 0) → Tendsto (fun n ↦ (Q n).real (A n)) atTop (𝓝 0)
-- The cutoff depends on the desired accuracy, not on the row.
private def Saturates (c : ℕ → ℕ → ℝ) : Prop := ∀ r : ℝ, r < 1 → ∃ k, ∀ᶠ n in atTop, r < c k n

private noncomputable def cut {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (Q P :
    (n : ℕ) → Measure (Ω n)) (k n : ℕ) := overlap (Q n) (P n) 1 (k + 1)

-- If no fixed cutoff works eventually, retain a bad row for each increasing cutoff.
private lemma diagonal {c : ℕ → ℕ → ℝ} (no : ¬ Saturates c) : ∃ r : ℝ, r < 1 ∧ ∃ s : ℕ → ℕ,
    StrictMono s ∧ ∀ k, c k (s k) ≤ r := by
  unfold Saturates at no
  push Not at no
  obtain ⟨r, hr, h⟩ := no
  have chooseN (k N : ℕ) : ∃ n, N < n ∧ c k n ≤ r := by
    have bad : ∃ᶠ n in atTop, c k n ≤ r := by
      simpa only [Filter.Frequently, not_le, not_not] using h k
    exact (bad.and_eventually (eventually_gt_atTop N)).exists.imp fun _ h ↦ h.symm
  choose nxt hn using chooseN
  let s : ℕ → ℕ := Nat.rec (nxt 0 0) (fun k last ↦ nxt (k + 1) last)
  have inc : StrictMono s := strictMono_nat_of_lt_succ fun k ↦ by
    simpa only [s] using (hn (k + 1) (s k)).1
  refine ⟨r, hr, s, inc, ?_⟩
  intro k; cases k with
  | zero => rw [show s 0 = nxt 0 0 by rfl]; exact (hn 0 0).2
  | succ k => simpa only [s] using (hn (k + 1) (s k)).2

section Rows
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P Q : (n : ℕ) → Measure (Ω n))
  [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]

private lemma events_saturation : Events Q P ↔ Saturates (cut Q P) := by
  classical
  constructor
  · intro ev; by_contra bad
    obtain ⟨r, hr, s, hm, bad⟩ := diagonal bad
    -- Extend the cutoff index from the selected rows to all rows, still tending to infinity.
    let j (n : ℕ) := if n ∈ range s then Function.invFun s n else n
    have js k : j (s k) = k := by
      simp only [j, mem_range_self, ite_true]
      exact Function.leftInverse_invFun hm.injective k
    have large : Tendsto j atTop atTop := by
      refine tendsto_atTop.mpr fun k ↦ ?_
      filter_upwards [eventually_ge_atTop (max k (s k))] with n hn
      by_cases h : n ∈ range s
      · obtain ⟨m, rfl⟩ := h
        rw [js]
        exact hm.le_iff_le.mp ((le_max_right ..).trans hn)
      · simp only [j, h, ite_false]; exact (le_max_left ..).trans hn
    have opt (n : ℕ) := (test_min (Q n) (P n) (u := 1) (v := (j n : ℝ) + 1)
      zero_le_one (by positivity)).1
    choose A hA eq using opt
    have c_eq n : cut Q P (j n) n = ((j n : ℝ) + 1) * (P n).real (A n) + (Q n).real (A n)ᶜ :=
      by simpa [cut] using eq n
    have c_le n : cut Q P (j n) n ≤ 1 := by
      have h := (test_min (Q n) (P n) (u := 1) (v := (j n : ℝ) + 1) zero_le_one
        (by positivity)).2 ⟨∅, MeasurableSet.empty, rfl⟩
      simpa [cut] using h
    have p_le n : (P n).real (A n) ≤ 1 / ((j n : ℝ) + 1) := by
      apply (le_div_iff₀ (by positivity)).mpr
      rw [mul_comm]
      have h := c_le n
      rw [c_eq] at h
      linarith [measureReal_nonneg (μ := Q n) (s := (A n)ᶜ)]
    have lim : Tendsto (fun n ↦ (P n).real (A n)) atTop (𝓝 0) := by
      apply squeeze_zero (fun _ ↦ measureReal_nonneg) p_le
      exact (tendsto_atTop_add_const_right atTop (1 : ℝ)
        (tendsto_natCast_atTop_atTop.comp large)).const_div_atTop 1
    have qlim := (ev A hA lim).comp hm.tendsto_atTop
    have qb (k : ℕ) : 1 - r ≤ (Q (s k)).real (A (s k)) := by
      have eq := c_eq (s k); rw [js, measureReal_compl (hA _), probReal_univ] at eq
      have pos : 0 ≤ ((k : ℝ) + 1) * (P (s k)).real (A (s k)) := by positivity
      linarith [bad k]
    have le : 1 - r ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds qlim qb
    linarith
  · intro sat A hA lim
    apply (tendsto_order.mpr ⟨fun b hb ↦ Eventually.of_forall (fun n ↦
      hb.trans_le measureReal_nonneg), ?_⟩)
    intro ε he
    obtain ⟨k, hk⟩ := sat (1 - ε / 2) (by linarith)
    have l := lim.const_mul ((k : ℝ) + 1); rw [mul_zero] at l
    filter_upwards [hk, l.eventually_lt_const (show 0 < ε / 2 by linarith)] with n hn hsmall
    have le := (test_min (Q n) (P n) (u := 1) (v :=
      (k : ℝ) + 1) zero_le_one (by positivity)).2 ⟨A n, hA n, rfl⟩
    rw [one_mul, measureReal_compl (hA _), probReal_univ] at le
    change 1 - ε / 2 < overlap _ _ _ _ at hn
    linarith
end Rows

private noncomputable def law {S : Type*} [MeasurableSpace S] (Q P : Measure S)
    [IsProbabilityMeasure P] : ProbabilityMeasure ℝ≥0 :=
  ⟨P.map (ratio Q P), ⟨by rw [Measure.map_apply (ratio_meas ..) MeasurableSet.univ]; simp⟩⟩

private lemma law_mean_le {S : Type*} [MeasurableSpace S] (Q P : Measure S)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ∫⁻ x, (x : ℝ≥0∞) ∂(law Q P : Measure ℝ≥0) ≤ 1 := by
  change ∫⁻ x, (x : ℝ≥0∞) ∂P.map (ratio Q P) ≤ 1
  rw [lintegral_map (by fun_prop) (ratio_meas ..)]
  calc
    _ = ∫⁻ x, Q.rnDeriv P x ∂P := lintegral_congr_ae ((Q.rnDeriv_lt_top P).mono
      fun x hx ↦ ENNReal.coe_toNNReal hx.ne)
    _ ≤ _ := (Q.lintegral_rnDeriv_le (ν := P)).trans_eq (measure_univ (μ := Q))

private lemma law_compact {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P Q : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    [∀ n, IsProbabilityMeasure (Q n)] : IsCompact (closure (range (fun n ↦ law (Q n) (P n)))) := by
  apply isCompact_closure_of_isTightMeasureSet
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε he
  obtain ⟨δ, hd, hδ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp he
  have hd' : 0 < δ := ENNReal.coe_pos.mp hd
  let K := δ⁻¹
  refine ⟨Icc 0 K, isCompact_Icc, ?_⟩
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  have hk : (K : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (inv_ne_zero hd'.ne')
  have h := meas_ge_le_lintegral_div (μ := (law (Q n) (P n) : Measure ℝ≥0)) (f := fun x : ℝ≥0 ↦
    (x : ℝ≥0∞)) (by fun_prop) hk ENNReal.coe_ne_top
  apply (measure_mono (t := {x : ℝ≥0 | (K : ℝ≥0∞) ≤ x}) ?_).trans (h.trans ?_)
  · intro x hx
    apply ENNReal.coe_le_coe.mpr
    by_contra! hlt
    exact hx ⟨zero_le, hlt.le⟩
  · apply le_trans (b := (1 : ℝ≥0∞) / K) (by gcongr; exact law_mean_le ..)
    simpa [K, ENNReal.coe_inv hd'.ne', one_div] using hδ.le

private def Fills (v : ℕ → ℝ) : Prop := ∀ r : ℝ, r < 1 → ∃ k, r < v k

-- On a relatively compact sequence of laws, bounded continuous tests detect saturation
-- on subsequential limits. Monotonicity compares a fixed test to the growing diagonal one.
private lemma saturated_limits {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (p : ℕ → X) (compact : IsCompact (closure (range p))) (c : ℕ → ℕ → ℝ) (J : X → ℕ → ℝ)
    (mono : ∀ n, Monotone fun k ↦ c k n)
    (cont : ∀ (s : ℕ → ℕ) (v : X), Tendsto (p ∘ s) atTop (𝓝 v) → ∀ k,
      Tendsto (fun i ↦ c k (s i)) atTop (𝓝 (J v k))) :
    Saturates c ↔ ∀ (s : ℕ → ℕ), StrictMono s → ∀ v : X, Tendsto (p ∘ s) atTop (𝓝 v) →
      Fills (J v) := by
  constructor
  · intro h s hs v lim r hr
    obtain ⟨q, hrq, hq⟩ := exists_between hr
    obtain ⟨k, hk⟩ := h q hq
    exact ⟨k, hrq.trans_le (ge_of_tendsto (cont s v lim k) ((hs.tendsto_atTop.eventually
      hk).mono fun n hn ↦ hn.le))⟩
  · intro all; by_contra bad
    obtain ⟨r, hr, s, hs, low⟩ := diagonal bad
    obtain ⟨v, _, g, hg, lim⟩ := compact.tendsto_subseq (fun i ↦ subset_closure
      (show p (s i) ∈ range p from ⟨_, rfl⟩))
    obtain ⟨k, hk⟩ := all (s ∘ g) (hs.comp hg) v lim r hr
    have upper : J v k ≤ r := le_of_tendsto (cont (s ∘ g) v lim k) (by
      filter_upwards [hg.tendsto_atTop.eventually_ge_atTop k] with i hi
      exact (mono _ hi).trans (low (g i)))
    exact (not_lt_of_ge upper) hk

private noncomputable def clip (u v : ℝ≥0) : ℝ≥0 →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ℝ≥0 ↦ min ((u : ℝ) * (x : ℝ)) (v : ℝ))
    (by fun_prop) v (fun x ↦ by
      change |min ((u : ℝ) * (x : ℝ)) (v : ℝ)| ≤ v
      exact abs_le.mpr ⟨(neg_nonpos.mpr v.2).trans (le_min (mul_nonneg u.2 x.2) v.2),
        min_le_right ..⟩)

private noncomputable def moment (u v : ℝ≥0) (μ : ProbabilityMeasure ℝ≥0) :=
  ∫ x, clip u v x ∂(μ : Measure ℝ≥0)

private lemma moment_law {S : Type*} [MeasurableSpace S] (Q P :
    Measure S) [IsProbabilityMeasure P] (u v : ℝ≥0) : moment u v (law Q P) = overlap Q P u v :=
    integral_map (ratio_meas ..).aemeasurable (clip u v).continuous.aestronglyMeasurable

private lemma moments_mono (ν : ProbabilityMeasure ℝ≥0) {u v u' v' : ℝ≥0}
    (hu : u ≤ u') (hv : v ≤ v') : moment u v ν ≤ moment u' v' ν := by
  apply integral_mono (clip u v |>.integrable _) (clip u' v' |>.integrable _)
  intro x
  exact min_le_min (mul_le_mul_of_nonneg_right hu x.2) hv

private lemma moments_cont {p : ℕ → ProbabilityMeasure ℝ≥0} {ν : ProbabilityMeasure ℝ≥0}
    (h : Tendsto p atTop (𝓝 ν)) (u v : ℝ≥0) :
    Tendsto (fun k ↦ moment u v (p k)) atTop (𝓝 (moment u v ν)) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h (clip u v)

private lemma fills_iff {J : ℕ → ℝ} (hb : ∀ k, J k ≤ 1) :
    Fills J ↔ (⨆ k, ENNReal.ofReal (J k)) = 1 := by
  have hi : (⨆ k, ENNReal.ofReal (J k)) ≤ 1 := iSup_le fun k ↦ by
    simpa using ENNReal.ofReal_le_ofReal (hb k)
  constructor
  · intro h; apply hi.antisymm; by_contra! lt
    have hf : (⨆ k, ENNReal.ofReal (J k)) ≠ ∞ := (hi.trans_lt ENNReal.one_lt_top).ne
    have lr : (⨆ k, ENNReal.ofReal (J k)).toReal < 1 := by
      simpa using (ENNReal.toReal_lt_toReal hf ENNReal.one_ne_top).mpr lt
    obtain ⟨k, hk⟩ := h _ lr
    have := ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg |>.mpr hk
    rw [ENNReal.ofReal_toReal hf] at this; exact (not_lt_of_ge (le_iSup _ k)) this
  · intro eq r hr
    by_cases neg : r < 0
    · by_contra! h
      have zero : (⨆ k, ENNReal.ofReal (J k)) = 0 := by
        apply le_antisymm _ zero_le
        apply iSup_le; intro k; rw [ENNReal.ofReal_eq_zero.mpr ((h k).trans neg.le)]
      rw [zero] at eq; exact zero_ne_one eq
    have hh : ENNReal.ofReal r < ⨆ k, ENNReal.ofReal (J k) := by
      rw [eq, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_of_not_gt neg) |>.mpr hr
    obtain ⟨k, hk⟩ := lt_iSup_iff.mp hh
    exact ⟨k, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_of_not_gt neg)).mp hk⟩

private lemma moment_enn (ν : ProbabilityMeasure ℝ≥0) (u v : ℝ≥0) :
    ENNReal.ofReal (moment u v ν) = ∫⁻ x, ((min (u * x) v : ℝ≥0) : ℝ≥0∞) ∂(ν : Measure ℝ≥0) := by
  rw [moment, ofReal_integral_eq_lintegral_ofReal (clip u v |>.integrable _) (ae_of_all _ fun x ↦
    le_min (mul_nonneg u.2 x.2) v.2)]
  congr 1
  funext x
  change ENNReal.ofReal (min ((u : ℝ) * (x : ℝ)) v) = _
  norm_cast
  exact ENNReal.ofReal_coe_nnreal

private abbrev cap (k : ℕ) : ℝ≥0 := k + 1

-- The two possible limits of the clipped tests: first moment and mass away from zero.
private lemma mean_sup (ν : ProbabilityMeasure ℝ≥0) : (⨆ k, ENNReal.ofReal (moment 1 (cap k) ν)) =
    ∫⁻ x, (x : ℝ≥0∞) ∂(ν : Measure ℝ≥0) := by
  simp only [moment_enn, one_mul]; rw [← lintegral_iSup]; rotate_left
  · intro k; fun_prop
  · intro k l h x
    apply ENNReal.coe_le_coe.mpr
    apply min_le_min_left
    unfold cap
    gcongr
  apply lintegral_congr; intro x; apply le_antisymm
  · apply iSup_le; intro k; exact ENNReal.coe_le_coe.mpr (min_le_left ..)
  · obtain ⟨k, hk⟩ := exists_nat_gt x
    apply le_iSup_of_le k
    rw [min_eq_left (show x ≤ cap k by unfold cap; exact hk.le.trans (le_self_add ..))]

private lemma positive_sup (ν : ProbabilityMeasure ℝ≥0) : (⨆ k,
    ENNReal.ofReal (moment (cap k) 1 ν)) = (ν : Measure ℝ≥0) {x | 0 < x} := by
  simp only [moment_enn]; rw [← lintegral_iSup]; rotate_left
  · intro k; fun_prop
  · intro k l h x
    apply ENNReal.coe_le_coe.mpr
    apply min_le_min_right
    gcongr
    exact_mod_cast Nat.succ_le_succ h
  change _ = (ν : Measure ℝ≥0) (Ioi 0)
  rw [← lintegral_indicator_one (μ := (ν : Measure ℝ≥0)) (measurableSet_Ioi (a := (0 : ℝ≥0)))]
  apply lintegral_congr; intro x; by_cases pos : 0 < x
  · rw [indicator_of_mem pos, Pi.one_apply]; apply le_antisymm
    · exact iSup_le fun k ↦ by exact_mod_cast (min_le_right (cap k * x) 1)
    · obtain ⟨k, hk⟩ := exists_nat_gt x⁻¹
      have le : 1 ≤ cap k * x := by
        rw [← div_le_iff₀ pos, one_div]
        exact hk.le.trans (le_self_add ..)
      apply le_iSup_of_le k; rw [min_eq_right le]; rfl
  · have eq : x = 0 := le_antisymm (le_of_not_gt pos) zero_le; subst x; simp

private lemma weak_iff {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P Q :
    (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] (s : ℕ → ℕ) (ν :
    ProbabilityMeasure ℝ≥0) :
    TendstoInDistribution (fun k ↦ ratio (Q (s k)) (P (s k))) atTop id (fun k ↦
      P (s k)) (ν : Measure ℝ≥0) ↔ Tendsto ((fun n ↦ law (Q n) (P n)) ∘ s) atTop (𝓝 ν) := by
  have eq : (⟨(ν : Measure ℝ≥0).map id, by rw [Measure.map_id]; infer_instance⟩ :
    ProbabilityMeasure ℝ≥0) = ν := ProbabilityMeasure.toMeasure_injective Measure.map_id
  exact ⟨fun h ↦ eq ▸ h.tendsto, fun h ↦ ⟨fun _ ↦ (ratio_meas ..).aemeasurable,
    measurable_id.aemeasurable, eq.symm ▸ h⟩⟩

private lemma cap_le_one {S : Type*} [MeasurableSpace S] (Q P :
    Measure S) [IsProbabilityMeasure Q] [IsProbabilityMeasure P] (k : ℕ) : overlap Q P 1 (cap k) ≤
    1 := by
  simpa using (test_min Q P zero_le_one (cap k).2).2 ⟨∅, MeasurableSet.empty, rfl⟩

private lemma criteria {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P Q :
    (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)] :
    (Events Q P ↔ ∀ s : ℕ → ℕ, StrictMono s → ∀ ν : ProbabilityMeasure ℝ≥0,
      TendstoInDistribution (fun k ↦ ratio (Q (s k)) (P (s k))) atTop id (fun k ↦
        P (s k)) (ν : Measure ℝ≥0) → ∫⁻ v, (v : ℝ≥0∞) ∂(ν : Measure ℝ≥0) = 1) ∧
    (Events Q P ↔ ∀ s : ℕ → ℕ, StrictMono s → ∀ ν : ProbabilityMeasure ℝ≥0,
      TendstoInDistribution (fun k ↦ ratio (P (s k)) (Q (s k))) atTop id (fun k ↦
        Q (s k)) (ν : Measure ℝ≥0) → (ν : Measure ℝ≥0) {u | 0 < u} = 1) := by
  let c := cut Q P
  let F (n : ℕ) := law (Q n) (P n); let R (n : ℕ) := law (P n) (Q n)
  have forward (k n : ℕ) : c k n = moment 1 (cap k) (F n) := (moment_law (Q n) (P n) 1 (cap k)).symm
  have back (k n : ℕ) : c k n = moment (cap k) 1 (R n) := by
    rw [moment_law]
    exact overlap_swap _ _ zero_le_one (cap k).2
  have mono (n : ℕ) : Monotone (fun k ↦ c k n) := by
    intro k l h; change c k n ≤ c l n
    rw [forward, forward]; apply moments_mono _ le_rfl; unfold cap; gcongr
  have bound (k n : ℕ) : c k n ≤ 1 := cap_le_one ..
  have coF (s : ℕ → ℕ) (ν : ProbabilityMeasure ℝ≥0) (h : Tendsto (F ∘ s) atTop (𝓝 ν)) k :
      Tendsto (fun i ↦ c k (s i)) atTop (𝓝 (moment 1 (cap k) ν)) := by
    simp_rw [forward]
    exact moments_cont h ..
  have coR (s : ℕ → ℕ) (ν : ProbabilityMeasure ℝ≥0) (h : Tendsto (R ∘ s) atTop (𝓝 ν)) k :
      Tendsto (fun i ↦ c k (s i)) atTop (𝓝 (moment (cap k) 1 ν)) := by
    simp_rw [back]
    exact moments_cont h ..
  rw [events_saturation]; constructor
  · rw [saturated_limits F (law_compact P Q) c _ mono coF]
    apply forall_congr'
    intro s
    apply imp_congr_right
    intro _
    apply forall_congr'
    intro ν
    rw [weak_iff]
    apply imp_congr_right
    intro lim
    rw [fills_iff (fun k ↦ le_of_tendsto' (coF s ν lim k) (fun i ↦ bound k (s i))), mean_sup]
  · rw [saturated_limits R (law_compact Q P) c _ mono coR]
    apply forall_congr'
    intro s
    apply imp_congr_right
    intro _
    apply forall_congr'
    intro ν
    rw [weak_iff]
    apply imp_congr_right
    intro lim
    rw [fills_iff (fun k ↦ le_of_tendsto' (coR s ν lim k) (fun i ↦ bound k (s i))), positive_sup]

section Rows
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P Q : (n : ℕ) → Measure (Ω n))
  [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]

private def RowEvents : Prop := ∀ A : (n : ℕ) → Set (Ω n), (∀ n, MeasurableSet (A n)) →
  Tendsto (fun n ↦ P n (A n)) atTop (𝓝 0) → Tendsto (fun n ↦ Q n (A n)) atTop (𝓝 0)

private lemma zero_iff_real {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P :
    (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] (A :
    (n : ℕ) → Set (Ω n)) : Tendsto (fun n ↦ P n (A n)) atTop (𝓝 0) ↔ Tendsto (fun n ↦
    (P n).real (A n)) atTop (𝓝 0) := by
  simpa only [measureReal_def, ENNReal.toReal_zero] using (ENNReal.tendsto_toReal_iff (f := fun n ↦
    P n (A n)) (fun n ↦ measure_ne_top (P n) (A n)) ENNReal.zero_ne_top).symm

private lemma real_events : RowEvents P Q ↔ Events Q P := by
  unfold RowEvents Events; simp_rw [zero_iff_real]

private lemma sigma_mk_meas (n : ℕ) : Measurable (Sigma.mk n : Ω n → Σ k, Ω k) := by
  intro B h; exact (MeasurableSpace.measurableSet_iInf.mp h n : _)

omit [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)] in
private lemma on_sigma : IsContiguous (fun n ↦ (Q n).map (Sigma.mk n)) (fun n ↦
    (P n).map (Sigma.mk n)) ↔ RowEvents P Q := by
  constructor
  · intro h A hm lim
    let B := {w : Σ n, Ω n | w.2 ∈ A w.1}
    have mb : MeasurableSet B := MeasurableSpace.measurableSet_iInf.mpr hm
    have pre (n : ℕ) : Sigma.mk n ⁻¹' B = A n := rfl
    have hp : Tendsto (fun n ↦ ((P n).map (Sigma.mk n)) B) atTop (𝓝 0) := by
      simpa only [Measure.map_apply (sigma_mk_meas _) mb, pre] using lim
    simpa only [Measure.map_apply (sigma_mk_meas _) mb, pre] using h (fun _ ↦ B) (fun _ ↦ mb) hp
  · intro h B hm lim
    let A (n : ℕ) := Sigma.mk n ⁻¹' B n
    simp only [Measure.map_apply (sigma_mk_meas _) (hm _)] at lim ⊢
    exact h A (fun n ↦ sigma_mk_meas n (hm n)) lim

private def ZeroStats : Prop := ∀ T : (n : ℕ) → Ω n → ℝ, (∀ n, Measurable (T n)) →
  (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω | ε ≤ |T n ω|}) atTop (𝓝 0)) →
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ Q n {ω | ε ≤ |T n ω|}) atTop (𝓝 0)

omit [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)] in
private lemma stats : RowEvents P Q ↔ ZeroStats P Q := by
  constructor
  · intro h T m lim ε pos
    exact h _ (fun n ↦ measurableSet_le measurable_const (measurable_norm.comp (m n))) (lim ε pos)
  · intro h A m lim
    classical
    let T (n : ℕ) := (A n).indicator (fun _ ↦ (1 : ℝ))
    have set_eq (n : ℕ) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) : {x | ε ≤ |T n x|} = A n := by
      ext x
      by_cases e : x ∈ A n <;> simp [T, e, h1, not_le.mpr h0]
    have big (n : ℕ) {ε : ℝ} (h1 : 1 < ε) : {x | ε ≤ |T n x|} = ∅ := by
      ext x
      by_cases e : x ∈ A n <;> simp [T, e, not_le.mpr h1, not_le.mpr (zero_lt_one.trans h1)]
    have res := h T (fun n ↦ measurable_const.indicator (m n)) (by
      intro ε he; by_cases hε : ε ≤ 1
      · simpa only [set_eq _ he hε] using lim
      · simp only [big _ (not_le.mp hε), measure_empty]
        exact tendsto_const_nhds) 1 one_pos
    simpa only [set_eq _ one_pos le_rfl] using res
end Rows

/- Notes on the proof; the docstring below stays as in the wanted declaration.

The proof compares the two likelihood-ratio laws using a common testing problem: clip the
forward ratio at `K`, or clip `K` times the reverse ratio at one. The two expectations are
equal, even with singular parts. The forward clips increase to the ratio and the reverse
clips to the indicator of positivity. Tightness supplies a further weak limit whenever
contiguity fails.

Source for the proof: J. Duchi, *Contiguity and Asymptotics*, Stanford Stats 300b (2021),
slides 13–7 and 13–8, https://web.stanford.edu/class/stats300b/Slides/13-contiguity.pdf. -/
/-- **Le Cam's first lemma, general contiguity characterization.** For probability measures
`P n` and `Q n` on possibly varying measurable spaces, contiguity of `Q` with respect to `P`
is equivalent to each of the following: every subsequential distributional limit of
`dP n / dQ n` under `Q n` is strictly positive almost surely; every subsequential
distributional limit of `dQ n / dP n` under `P n` has expectation one; and every measurable
real statistic converging to zero in `P n`-probability converges to zero in `Q n`-probability.
If the forward likelihood ratios converge in distribution along the full sequence,
contiguity is equivalent to their limit having expectation one.

The existing `IsContiguous` is applied to the measures transported by `Sigma.mk n` to the
measurable disjoint union `Sigma Ω`; the first equivalence identifies this with the original
measurable-event condition. Limits are represented by their probability laws on `ℝ≥0`, with
`id` as the limiting random variable. Expectation is the nonnegative Lebesgue integral, so
expectation one includes finiteness. `rnDeriv` is the density of the absolutely continuous
part of the Lebesgue decomposition: no absolute-continuity assumption is imposed.
`toNNReal` replaces infinity by zero only on a null set, by `Measure.rnDeriv_lt_top`.

Sources: A. W. van der Vaart,
*Asymptotic Statistics* (1998), Lemma 6.4, DOI 10.1017/CBO9780511802256 (not read; unverified);
E. L. Lehmann and J. P. Romano,
*Testing Statistical Hypotheses*, 3rd ed. (2005), Theorem 12.3.1,
DOI 10.1007/0-387-27605-X (not read; unverified); L. Le Cam, "Locally asymptotically normal
families of distributions", *University of California Publications in Statistics* 3 (1960),
37–98. -/
theorem leCam_first_lemma
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P Q : (n : ℕ) → Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)] :
    let forward : (n : ℕ) → Ω n → ℝ≥0 :=
      fun n ω => ((Q n).rnDeriv (P n) ω).toNNReal
    let reverse : (n : ℕ) → Ω n → ℝ≥0 :=
      fun n ω => ((P n).rnDeriv (Q n) ω).toNNReal
    let contiguous : Prop :=
      IsContiguous (fun n => (Q n).map (Sigma.mk n))
        (fun n => (P n).map (Sigma.mk n))
    let events : Prop :=
      ∀ A : (n : ℕ) → Set (Ω n), (∀ n, MeasurableSet (A n)) →
        Tendsto (fun n => P n (A n)) atTop (𝓝 0) →
        Tendsto (fun n => Q n (A n)) atTop (𝓝 0)
    let positiveLimits : Prop :=
      ∀ (s : ℕ → ℕ), StrictMono s → ∀ ν : ProbabilityMeasure ℝ≥0,
        TendstoInDistribution (fun k => reverse (s k)) atTop id
          (fun k => Q (s k)) (ν : Measure ℝ≥0) →
        (ν : Measure ℝ≥0) {u | 0 < u} = 1
    let unitMeanLimits : Prop :=
      ∀ (s : ℕ → ℕ), StrictMono s → ∀ ν : ProbabilityMeasure ℝ≥0,
        TendstoInDistribution (fun k => forward (s k)) atTop id
          (fun k => P (s k)) (ν : Measure ℝ≥0) →
        ∫⁻ v, (v : ℝ≥0∞) ∂(ν : Measure ℝ≥0) = 1
    let transfersZero : Prop :=
      ∀ T : (n : ℕ) → Ω n → ℝ, (∀ n, Measurable (T n)) →
        (∀ ε : ℝ, 0 < ε →
          Tendsto (fun n => P n {ω | ε ≤ |T n ω|}) atTop (𝓝 0)) →
        ∀ ε : ℝ, 0 < ε →
          Tendsto (fun n => Q n {ω | ε ≤ |T n ω|}) atTop (𝓝 0)
    (contiguous ↔ events) ∧
      (contiguous ↔ positiveLimits) ∧
      (contiguous ↔ unitMeanLimits) ∧
      (contiguous ↔ transfersZero) ∧
      (∀ ν : ProbabilityMeasure ℝ≥0,
        TendstoInDistribution forward atTop id P (ν : Measure ℝ≥0) →
          (contiguous ↔ ∫⁻ v, (v : ℝ≥0∞) ∂(ν : Measure ℝ≥0) = 1)) := by
  intro F R contiguous events positive unit transfers
  have ce : contiguous ↔ RowEvents P Q := on_sigma P Q
  have ev : contiguous ↔ Events Q P := ce.trans (real_events P Q)
  obtain ⟨cf, cr⟩ := criteria P Q
  refine ⟨ce, ev.trans cr, ev.trans cf, ce.trans (stats P Q), ?_⟩
  intro ν full
  constructor
  · intro h; exact cf.mp (ev.mp h) id strictMono_id ν full
  · intro mean; apply ev.mpr; apply cf.mpr; intro s hs μ lim
    have base := (weak_iff P Q id ν).mp full
    have unique : μ = ν := tendsto_nhds_unique ((weak_iff P Q s μ).mp lim) (base.comp
      hs.tendsto_atTop)
    rwa [unique]

end WantedExt.Probability.LeCamFirstLemmaWanted
