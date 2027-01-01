/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.HyperbolicMotions.Renormalization
import MathlibExt.Analysis.InnerProductSpace.WeakSequentialCompactness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A local variational inequality

For a finite family of continuous linear maps `L` between finite-dimensional real inner
product spaces, assume `Shift L` and `L i v ≠ 0` for every index. For any initial point
`x` there are a control `u` and a radius `R` satisfying `Optimal L x v u R`. The proof
uses convergence of the primitives at positive times and Fatou's lemma.
-/

noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace HyperbolicMotions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma weak_subsequence {R : ℝ} (hR : 0 < R) (u : ℕ → H) (hu : ∀ n, ‖u n‖ ≤ R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : H, ‖w‖ ≤ R ∧
      ∀ z, Tendsto (fun n ↦ ⟪u (φ n), z⟫) atTop (𝓝 ⟪w, z⟫) := by
  have h (n : ℕ) : ‖R⁻¹ • u n‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_le_iff₀ hR, mul_one]
    exact hu n
  obtain ⟨φ, hφ, z, hz, ht⟩ := WeakSequentialCompactness.exists_subseq_tendsto_inner
    (𝕜 := ℝ) (fun n ↦ R⁻¹ • u n) h
  refine ⟨φ, hφ, R • z, ?_, fun y ↦ ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    exact mul_le_of_le_one_right hR.le hz
  · simpa only [real_inner_smul_left, mul_inv_cancel_left₀ hR.ne'] using (ht y).const_mul R

/-- Half the squared norm of `u`, regarded as an extended nonnegative real number. -/
@[expose] public def kinetic (u : H) : ℝ≥0∞ := ENNReal.ofReal (‖u‖ ^ 2 / 2)

private lemma minimize {R : ℝ} (hR : 0 < R) (f : H → ℝ≥0∞)
    (hf : ∀ (u : ℕ → H) (w : H), (∀ z, Tendsto (fun n ↦ ⟪u n, z⟫) atTop (𝓝 ⟪w, z⟫)) →
      f w ≤ liminf (fun n ↦ f (u n)) atTop)
    (h : ∃ u, ‖u‖ ≤ R ∧ kinetic u + f u < ENNReal.ofReal (R ^ 2 / 2)) :
    ∃ u, ‖u‖ < R ∧ f u < ∞ ∧ ∀ w, ‖w‖ ≤ R → kinetic u + f u ≤ kinetic w + f w := by
  let S := (fun u ↦ kinetic u + f u) '' {u | ‖u‖ ≤ R}
  obtain ⟨v, hv, hv'⟩ := h
  have hne : S.Nonempty := ⟨_, v, hv, rfl⟩
  obtain ⟨a, -, ha, hmem⟩ := exists_seq_tendsto_sInf hne (OrderBot.bddBelow S)
  choose u hu he using hmem
  obtain ⟨φ, hφ, w, hw, ht⟩ := weak_subsequence hR u hu
  have hc : Tendsto (fun n ↦ kinetic (u (φ n)) + f (u (φ n))) atTop (𝓝 (sInf S)) := by
    simpa only [he, Function.comp_def] using ha.comp hφ.tendsto_atTop
  let k (n : ℕ) := ENNReal.ofReal (⟪u (φ n), w⟫ - ‖w‖ ^ 2 / 2)
  have hk : Tendsto k atTop (𝓝 (kinetic w)) := by
    have e : ⟪w, w⟫ - ‖w‖ ^ 2 / 2 = ‖w‖ ^ 2 / 2 := by rw [real_inner_self_eq_norm_sq]; ring
    rw [kinetic, ← e]
    exact ENNReal.tendsto_ofReal ((ht w).sub_const (‖w‖ ^ 2 / 2))
  have hk' (n : ℕ) : k n ≤ kinetic (u (φ n)) := by
    apply ENNReal.ofReal_le_ofReal
    have e := sq_nonneg ‖u (φ n) - w‖
    rw [norm_sub_sq_real] at e
    linarith
  have hkw : kinetic w ≤ sInf S := le_of_tendsto_of_tendsto hk hc
    (.of_forall fun n ↦ (hk' n).trans le_self_add)
  have hmin : kinetic w + f w ≤ sInf S := by
    rw [← ENNReal.le_sub_iff_add_le_left (show kinetic w ≠ ∞ from ENNReal.ofReal_ne_top) hkw]
    have ht' := (ENNReal.tendsto_sub (Or.inr (show kinetic w ≠ ∞ from ENNReal.ofReal_ne_top))).comp
      (hc.prodMk_nhds hk)
    refine (hf (u ∘ φ) w ht).trans ?_
    rw [← ht'.liminf_eq]
    refine liminf_le_liminf (.of_forall fun n ↦ ?_)
    exact ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top (add_le_add_left (hk' n) _)
  have hb := hmin.trans_lt ((sInf_le (show kinetic v + f v ∈ S from ⟨v, hv, rfl⟩)).trans_lt hv')
  refine ⟨w, ?_, lt_of_le_of_lt le_add_self (hb.trans ENNReal.ofReal_lt_top),
    fun z hz ↦ hmin.trans (sInf_le ⟨z, hz, rfl⟩)⟩
  have hlt := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp
    (lt_of_le_of_lt (show kinetic w ≤ _ from le_self_add) hb)
  nlinarith [norm_nonneg w]

variable {ι E F : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (L : ι → F →L[ℝ] E) (x v : F)

private def density (G : ℝ → ℝ≥0∞) (u : Control F) (t : ℝ) := potential L (path x v u t) - G t

private lemma meas_density {G : ℝ → ℝ≥0∞} (hG : Measurable G) (u : Control F) :
    Measurable (density L x v G u) := by
  exact ((continuous_potential L).comp (continuous_path x v u)).measurable.sub hG

variable [FiniteDimensional ℝ F]

private lemma lower_limit {G : ℝ → ℝ≥0∞} (hG : Measurable G) (hfin : ∀ t, G t ≠ ∞)
    (u : ℕ → Control F) (w : Control F)
    (hu : ∀ z, Tendsto (fun n ↦ ⟪u n, z⟫) atTop (𝓝 ⟪w, z⟫)) :
    (∫⁻ t in Ioi 0, density L x v G w t) ≤
      liminf (fun n ↦ ∫⁻ t in Ioi 0, density L x v G (u n) t) atTop := by
  refine le_trans ?_ (lintegral_liminf_le (fun n ↦ meas_density L x v hG (u n)))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hp : Tendsto (fun n ↦ path x v (u n) t) atTop (𝓝 (path x v w t)) :=
    tendsto_const_nhds.add (prim_tendsto hu (le_of_lt ht))
  have hd : Tendsto (fun n ↦ density L x v G (u n) t) atTop (𝓝 (density L x v G w t)) :=
    (ENNReal.tendsto_sub (Or.inr (hfin t))).comp
      (((continuous_potential L).continuousAt.tendsto.comp hp).prodMk_nhds tendsto_const_nhds)
  exact hd.liminf_eq.ge

/-- An interior control with finite potential integrals on `(a,b]` for positive `a`, minimizing
the kinetic term plus each such integral among controls of norm at most `R` whose paths agree
at positive times outside `(a,b]`. -/
public structure Optimal (u : Control F) (R : ℝ) : Prop where
  interior : ‖u‖ < R
  finite : ∀ a b, 0 < a → (∫⁻ t in Ioc a b, potential L (path x v u t)) < ∞
  compare : ∀ a b, 0 < a → ∀ w : Control F, ‖w‖ ≤ R →
    (∀ t > 0, t ∉ Ioc a b → path x v w t = path x v u t) →
    kinetic u + (∫⁻ t in Ioc a b, potential L (path x v u t)) ≤
      kinetic w + (∫⁻ t in Ioc a b, potential L (path x v w t))

/-- For a finite family `L` of continuous linear maps between finite-dimensional real inner
product spaces admitting a `Shift L`, any initial point `x`, and any velocity `v` with
`L i v ≠ 0` for every `i`, there exist a control `u` and a radius `R` with `Optimal L x v u R`.
-/
public theorem exists_optimal [FiniteDimensional ℝ E] (P : Shift L) (hv : ∀ i, L i v ≠ 0) :
    ∃ u : Control F, ∃ R : ℝ, Optimal L x v u R := by
  obtain ⟨R, hR, G, hG, hfin, hloc, hlo, hv'⟩ := exists_reference L P x v hv
  let D := density L x v G
  let J (u : Control F) := ∫⁻ t in Ioi 0, D u t
  obtain ⟨u, hu, hJ, hmin⟩ := minimize hR J (lower_limit L x v hG hfin) hv'
  have eq (a b : ℝ) (w : Control F) (hw : ‖w‖ ≤ R) :
      (∫⁻ t in Ioc a b, D w t) + (∫⁻ t in Ioc a b, G t) =
        ∫⁻ t in Ioc a b, potential L (path x v w t) := by
    rw [← lintegral_add_right _ hG]
    exact lintegral_congr fun t ↦ tsub_add_cancel_of_le (hlo w hw t)
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have split (a b : ℝ) (ha : 0 < a) (w : Control F) :
      (∫⁻ t in Ioc a b, D w t) + (∫⁻ t in (Ioc a b)ᶜ, D w t ∂μ) = J w := by
    have h : Ioc a b ⊆ Ioi (0 : ℝ) := fun _ ht ↦ ha.trans ht.1
    have he := lintegral_add_compl (μ := μ) (D w) (measurableSet_Ioc (a := a) (b := b))
    rwa [show μ.restrict (Ioc a b) = volume.restrict (Ioc a b) from
      Measure.restrict_restrict_of_subset h] at he
  refine ⟨u, R, hu, fun a b ha ↦ ?_, fun a b ha w hw he ↦ ?_⟩
  · rw [← eq a b u hu.le]
    exact ENNReal.add_lt_top.mpr ⟨lt_of_le_of_lt
      ((lintegral_mono_set (show Ioc a b ⊆ Ioi (0 : ℝ) from fun _ ht ↦ ha.trans ht.1))) hJ,
      hloc a b⟩
  · have hout : (∫⁻ t in (Ioc a b)ᶜ, D w t ∂μ) = ∫⁻ t in (Ioc a b)ᶜ, D u t ∂μ := by
      unfold μ
      rw [Measure.restrict_restrict measurableSet_Ioc.compl]
      refine setLIntegral_congr_fun (measurableSet_Ioc.compl.inter measurableSet_Ioi) ?_
      intro t ht
      simp only [D, density, he t ht.2 ht.1]
    have h := hmin w hw
    rw [← split a b ha u, ← split a b ha w, hout, ← add_assoc, ← add_assoc] at h
    have ht : (∫⁻ t in (Ioc a b)ᶜ, D u t ∂μ) ≠ ∞ := by
      rw [← split a b ha u] at hJ
      exact (ENNReal.add_lt_top.mp hJ).2.ne
    rw [← eq a b u hu.le, ← eq a b w hw, ← add_assoc, ← add_assoc]
    exact add_le_add_left ((ENNReal.add_le_add_iff_right ht).mp h) _

end HyperbolicMotions
