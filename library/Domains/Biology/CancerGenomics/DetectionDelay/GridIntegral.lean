/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DetectionDelay.WeightedMesh
public import MathlibExt.Probability.ItoFormula
public import MathlibExt.Probability.ItoDensity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Elementary approximation on the dyadic mesh

Clamp a continuous progressive integrand at a fixed height, then refine the grid.
A diagonal choice converges in the integrand distance on the whole horizon and hence
also on its prefixes. The left sums below use the original Brownian path and filtration.
-/

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

namespace Domains.Biology.CancerGenomics.DetectionDelay

@[expose] public noncomputable section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
variable {W H : ℝ≥0 → Ω → ℝ} {a t T : ℝ≥0}

/-- The real value of `Set.projIcc` for the interval `[-m,m]`. -/
def clampValue (m : ℕ) (x : ℝ) := max (-(m : ℝ)) (min (m : ℝ) x)

/-- `continuous_projIcc` gives continuity of clipping at a fixed height. -/
theorem clamp_cont (m : ℕ) : Continuous (clampValue m) :=
  continuous_subtype_val.comp (continuous_projIcc (h := neg_le_self (Nat.cast_nonneg (α := ℝ) m)))

/-- The range of `Set.projIcc` bounds the absolute value by the height. -/
theorem clamp_bound (m : ℕ) (x : ℝ) : |clampValue m x| ≤ m :=
  abs_le.mpr (Set.projIcc (-(m : ℝ)) m (neg_le_self (Nat.cast_nonneg m)) x).property

/-- `Set.projIcc_of_mem` fixes values with absolute value at most the height. -/
theorem clampValue_eq {m : ℕ} {x : ℝ} (hx : |x| ≤ m) : clampValue m x = x :=
  congrArg Subtype.val (Set.projIcc_of_mem (neg_le_self (Nat.cast_nonneg m)) (abs_le.mp hx))

private theorem clamp_diff (m : ℕ) (x : ℝ) : |clampValue m x - x| ≤ |x| := by
  by_cases hx : |x| ≤ m
  · rw [clampValue_eq hx, sub_self, abs_zero]
    exact abs_nonneg _
  have hm := Nat.cast_nonneg (α := ℝ) m
  rcases lt_or_ge x 0 with h|h
  · rw [abs_of_neg h] at hx ⊢
    rw [clampValue, min_eq_right (h.le.trans hm), max_eq_left (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  · rw [abs_of_nonneg h] at hx ⊢
    rw [clampValue, min_eq_left (by linarith), max_eq_right (by linarith),
      abs_of_nonpos (by linarith)]
    linarith

/-- The elementary left-point process on `2^j` equal cells up to `T`, with its
coefficients clipped at height `m`. -/
def gridStep (hH : Adapted F H) (T : ℝ≥0) (m j : ℕ) : ElementaryIntegrand F :=
  ElementaryIntegrand.leftPoint F hH (clamp_cont m).measurable (clamp_bound m) T (2 ^ j)

private theorem coe_mesh (T : ℝ≥0) (j k : ℕ) :
    (mesh T j k).toNNReal = T * k / (↑(2 ^ j : ℕ)) := by
  apply NNReal.coe_inj.mp
  rw [Real.coe_toNNReal _ (mesh_nonneg ..)]
  unfold mesh
  push_cast
  rfl

/-- The elementary integral through `t` as a sum of increments with both endpoints
capped at `t`. -/
theorem gridStep_integral (hH : Adapted F H) (W : ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) (m j : ℕ) (ω : Ω) :
    (gridStep hH T m j).itoIntegral W t ω = ∑ k ∈ Finset.range (2 ^ j),
      clampValue m (H (mesh T j k).toNNReal ω) *
        (W (min (mesh T j (k + 1)).toNNReal t) ω - W (min (mesh T j k).toNNReal t) ω) := by
  simp_rw [coe_mesh]
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ => clampValue m (H (T * k / (↑(2 ^ j : ℕ))) ω) *
    (W (min (T * (↑(k + 1 : ℕ)) / (↑(2 ^ j : ℕ))) t) ω -
      W (min (T * k / (↑(2 ^ j : ℕ))) t) ω)) _

private theorem last_left (T : ℝ≥0) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) T) (j : ℕ) :
    ∃ i : Fin (2 ^ j), mesh T j i < s ∧ s ≤ mesh T j (i.val + 1) := by
  have hpos : 0 < cut T j s := (lt_cut_iff T j 0 hs.2).mpr (by simpa using hs.1)
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hle := cut_le T j s
  rw [hi] at hle
  refine ⟨⟨i, hle⟩, (lt_cut_iff T j i hs.2).mp (by omega), ?_⟩
  simpa only [hi] using (cut_spec T j (Ioc_subset_Icc_self hs)).1

private theorem step_value (hH : Adapted F H) (m j : ℕ) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) T) (ω : Ω) :
    ∃ v : ℝ, |v - s| ≤ spacing T j ∧ (gridStep hH T m j).toProcess s.toNNReal ω =
      clampValue m (H v.toNNReal ω) := by
  obtain ⟨i, hi, hi'⟩ := last_left T hs j
  refine ⟨mesh T j i, ?_, ?_⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr hi.le)]
    rw [mesh_succ] at hi'
    linarith
  · let K := gridStep hH T m j
    have hmem : s.toNNReal ∈ Ioc (K.time i.castSucc) (K.time i.succ) := by
      change s.toNNReal ∈ Ioc (T * i.val / (↑(2 ^ j : ℕ))) (T * (↑(i.val + 1)) / (↑(2 ^ j : ℕ)))
      rw [← coe_mesh, ← coe_mesh]
      constructor
      · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (mesh_nonneg ..), Real.coe_toNNReal _ hs.1.le]
        exact hi
      · exact Real.toNNReal_mono hi'
    rw [K.toProcess_eq_of_mem hmem ω, coe_mesh]
    rfl

private theorem approximation {X : ℕ → ℝ≥0 → Ω → ℝ}
    (hm : ∀ j, Measurable (fun p : ℝ × Ω => X j p.1.toNNReal p.2))
    (hn : Measurable (fun p : ℝ × Ω => H p.1.toNNReal p.2))
    {g : Ω × ℝ → ℝ≥0∞} (hg : Measurable g)
    (hfin : (∫⁻ ω, ∫⁻ s in Ioc (0 : ℝ) T, g (ω, s) ∂volume ∂P) ≠ ⊤)
    (hb : ∀ j ω s, s ∈ Ioc (0 : ℝ) T → ‖X j s.toNNReal ω - H s.toNNReal ω‖ₑ ^ 2 ≤ g (ω, s))
    (hp : ∀ ω s, s ∈ Ioc (0 : ℝ) T →
      Tendsto (fun j => X j s.toNNReal ω) atTop (𝓝 (H s.toNNReal ω))) :
    Tendsto (fun j => integrandDist P (X j) H T) atTop (𝓝 0) := by
  let μ := P.prod (volume.restrict (Ioc (0 : ℝ) T))
  let e (j : ℕ) (p : Ω × ℝ) := ‖X j p.2.toNNReal p.1 - H p.2.toNNReal p.1‖ₑ ^ 2
  have he (j) : Measurable (e j) := (((hm j).sub hn).comp measurable_swap).eNorm.pow_const 2
  have hmem : ∀ᵐ p ∂μ, p.2 ∈ Ioc (0 : ℝ) T :=
    (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioc)).2
      (ae_of_all _ fun _ => ae_restrict_mem measurableSet_Ioc)
  have lim := tendsto_lintegral_of_dominated_convergence (μ := μ) (f := fun _ => 0) g he
    (fun j => hmem.mono fun p h => hb j p.1 p.2 h) (by rwa [lintegral_prod _ hg.aemeasurable])
    (hmem.mono fun p h => by
      have h₀ := (continuous_eNorm.tendsto _).comp ((hp p.1 p.2 h).sub_const (H p.2.toNNReal p.1))
      simpa [e, Function.comp_def] using ENNReal.Tendsto.pow (n := 2) h₀)
  have eq (j) : integrandDist P (X j) H T = ∫⁻ p, e j p ∂μ :=
    (lintegral_prod _ (he j).aemeasurable).symm
  simp_rw [eq]
  simpa using lim

private def clipped (H : ℝ≥0 → Ω → ℝ) (m : ℕ) (s : ℝ≥0) (ω : Ω) := clampValue m (H s ω)

private theorem grid_approx [IsFiniteMeasure P] (hH : IsProgressive F H)
    (hc : ∀ ω, Continuous (H · ω)) (T : ℝ≥0) (m : ℕ) :
    Tendsto (fun j => integrandDist P (gridStep hH.adapted T m j).toProcess (clipped H m) T)
      atTop (𝓝 0) := by
  apply approximation (fun j => (gridStep hH.adapted T m j).measurable_toProcess)
    ((clamp_cont m).measurable.comp (IsProgressive.measurable_toNNReal hH))
    (g := fun _ => ‖(2 * m : ℝ)‖ₑ ^ 2) measurable_const
  · simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      ENNReal.ofReal_coe_nnreal]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by finiteness) (by simp)) (measure_ne_top _ _)
  · intro j ω s hs
    obtain ⟨v, _, hv⟩ := step_value hH.adapted m j hs ω
    rw [hv, clipped]
    apply pow_le_pow_left' _ 2
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (by positivity : 0 ≤ (2 * m : ℝ))]
    apply ENNReal.ofReal_le_ofReal
    exact (abs_sub ..).trans (by rw [two_mul]; exact add_le_add (clamp_bound ..) (clamp_bound ..))
  · intro ω s hs
    choose v hv hval using fun j => step_value hH.adapted m j hs ω
    have ht : Tendsto v atTop (𝓝 s) := by
      rw [Metric.tendsto_nhds]
      intro ε he
      filter_upwards [(spacing_tendsto T).eventually_lt_const he] with j hj
      rw [Real.dist_eq]
      exact (hv j).trans_lt hj
    exact (((clamp_cont m).comp ((hc ω).comp continuous_real_toNNReal)).tendsto s |>.comp ht).congr
      fun j => (hval j).symm

private theorem choose_grid [IsFiniteMeasure P] (hH : IsProgressive F H)
    (hc : ∀ ω, Continuous (H · ω)) {T : ℝ≥0}
    (hfin : integrandDist P H (fun _ _ => 0) T ≠ ⊤) :
    ∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧
      Tendsto (fun m => integrandDist P (gridStep hH.adapted T m (N m)).toProcess H T)
        atTop (𝓝 0) := by
  have hm := IsProgressive.measurable_toNNReal hH
  have hm' (m) : Measurable (fun p : ℝ × Ω => clipped H m p.1.toNNReal p.2) :=
    (clamp_cont m).measurable.comp hm
  have hlim : Tendsto (fun m => integrandDist P (clipped H m) H T) atTop (𝓝 0) := by
    apply approximation hm' hm (g := fun p => ‖H p.2.toNNReal p.1‖ₑ ^ 2)
      ((hm.comp measurable_swap).eNorm.pow_const 2) (by simpa [integrandDist] using hfin)
    · intro m ω s _
      simp only [clipped, Real.eNorm_eq_ofReal_abs]
      exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (clamp_diff m _)) 2
    · intro ω s _
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |H s.toNNReal ω|)]
        with m h
      exact (clampValue_eq h).symm
  have he (m : ℕ) : ∃ j ≥ m, integrandDist P (gridStep hH.adapted T m j).toProcess (clipped H m) T <
      ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    have hp : 0 < ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.2 (by finiteness)
    exact ((eventually_ge_atTop m).and ((grid_approx hH hc T m).eventually_lt_const hp)).exists
  choose N hN hN' using he
  refine ⟨N, tendsto_atTop_mono hN tendsto_id, ?_⟩
  have hi : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hb := (ENNReal.Tendsto.const_mul hi (a := 2) (Or.inr (by norm_num))).add
    (ENNReal.Tendsto.const_mul hlim (a := 2) (Or.inr (by norm_num)))
  simp only [mul_zero, zero_add] at hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => zero_le)
  intro m
  have hs : integrandDist P H (clipped H m) T = integrandDist P (clipped H m) H T := by
    unfold integrandDist
    simp only [Real.eNorm_eq_ofReal_abs, abs_sub_comm (H _ _)]
  apply (integrandDist_le (gridStep hH.adapted T m (N m)).measurable_toProcess hm (hm' m) T).trans
  rw [hs]
  exact add_le_add (mul_le_mul_right (hN' m).le _) le_rfl

private theorem endpoint_convergence (hW : IsPreBrownianReal W P) (hWF : Adapted F W)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance) (F s) P)
    (hH : IsProgressive F H) {K : ℕ → ElementaryIntegrand F}
    (hK : Tendsto (fun n => integrandDist P (K n).toProcess H T) atTop (𝓝 0))
    (ht : t ≤ T) :
    Tendsto (fun n => toL2 P ((K n).itoIntegral W t)) atTop (𝓝 (itoIntegralL2 P F W H t)) := by
  apply tendsto_toL2_itoIntegral hW hWF hInd
    (measurable_restrictIoc (IsProgressive.measurable_toNNReal hH) t)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hK (fun _ => zero_le)
  intro n
  exact lintegral_mono fun _ => lintegral_mono_set (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr ht))

/-- On a probability space, let the adapted pre-Brownian driver have each increment
independent of the past and take `a ≤ T`. A common sequence of grid levels and clipping
heights tends to infinity with the
property that the differences of elementary integrals at `T` and `a` converge almost
surely to the difference of the two Itô integrals. The process must be progressive,
continuous on every path, and of finite integrated energy through `T`. -/
theorem gridStep_subseq [IsProbabilityMeasure P] (hW : IsPreBrownianReal W P) (hWF : Adapted F W)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance) (F s) P)
    (hH : IsProgressive F H) (hc : ∀ ω, Continuous (H · ω)) (ha : a ≤ T)
    (hfin : integrandDist P H (fun _ _ => 0) T ≠ ⊤) :
    ∃ m j : ℕ → ℕ, Tendsto m atTop atTop ∧ Tendsto j atTop atTop ∧
      ∀ᵐ ω ∂P, Tendsto (fun i =>
        (gridStep hH.adapted T (m i) (j i)).itoIntegral W T ω -
        (gridStep hH.adapted T (m i) (j i)).itoIntegral W a ω) atTop
        (𝓝 (itoIntegral P F W H T ω - itoIntegral P F W H a ω)) := by
  obtain ⟨N, hN, hK⟩ := choose_grid hH hc hfin
  let K := fun m => gridStep hH.adapted T m (N m)
  have ht := endpoint_convergence (K := K) hW hWF hInd hH hK le_rfl
  have ha' := endpoint_convergence (K := K) hW hWF hInd hH hK ha
  obtain ⟨m, hm, hω⟩ := (tendstoInMeasure_of_tendsto_Lp (ht.sub ha')).exists_seq_tendsto_ae
  have he (n) (t : ℝ≥0) : (toL2 P ((K n).itoIntegral W t) : Ω → ℝ) =ᵐ[P] (K n).itoIntegral W t := by
    have hh := (K n).memLp_itoIntegral hW t
    simp only [toL2, hh, ↓reduceDIte]
    exact hh.coeFn_toLp
  have hd (n) : ((toL2 P ((K n).itoIntegral W T) - toL2 P ((K n).itoIntegral W a) :
      Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] (K n).itoIntegral W T - (K n).itoIntegral W a := by
    exact (Lp.coeFn_sub ..).trans ((he n T).sub (he n a))
  have hd' : ∀ᵐ ω ∂P, ∀ n, (toL2 P ((K n).itoIntegral W T) -
      toL2 P ((K n).itoIntegral W a) : Lp ℝ 2 P) ω =
      (K n).itoIntegral W T ω - (K n).itoIntegral W a ω := ae_all_iff.mpr hd
  refine ⟨m, N ∘ m, hm.tendsto_atTop, hN.comp hm.tendsto_atTop, ?_⟩
  filter_upwards [hω, hd', Lp.coeFn_sub (itoIntegralL2 P F W H T) (itoIntegralL2 P F W H a),
    itoIntegral_ae_eq P F W H T, itoIntegral_ae_eq P F W H a] with ω hω he hd ht' ha''
  rw [ht', ha'', ← Pi.sub_apply, ← hd]
  exact hω.congr fun i => he (m i)

end

end Domains.Biology.CancerGenomics.DetectionDelay
