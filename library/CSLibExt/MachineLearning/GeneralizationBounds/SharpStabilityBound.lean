/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GeneralizationBounds.Stability
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.ComputerScience.MixedMomentGrowth
import MathlibExt.ComputerScience.WeaklyCorrelatedMoment
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# High-probability generalization of uniformly stable algorithms with a single logarithmic factor

A learning algorithm is $\gamma$-uniformly stable when replacing one of its $n$ examples changes the
loss of its output at every point by at most $\gamma$. How far can the risk of its output be from
the empirical risk, with probability $1 - \delta$ over an i.i.d. sample? For a loss in $[0, L]$ the
gap is at most a constant times $\gamma \lambda \ln n + L \sqrt{\lambda / n}$, where
$\lambda = \ln(e/\delta) = 1 + \ln(1/\delta)$; here the constants are $600$ and $16$; square roots
of negative numbers are read as $0$, and for $\delta \ge 1$ the confidence claim is trivial.

* `highProbability_generalization_of_uniformlyStable`: for an i.i.d. sample of $n \ge 1$ examples, a
  loss with values in $[0, L]$ whose profile $(S, z) \mapsto \ell(A(S), z)$ is measurable, a
  $\gamma$-uniformly stable algorithm $A$, $\delta > 0$ and $\lambda = 1 + \ln(1/\delta)$, with
  probability at least $1 - \delta$ the risk $R$ and the empirical risk $\hat R_S$ satisfy
  $|R(A(S)) - \hat R_S(A(S))| \le 600 \gamma \lambda \ln n + 16 L \sqrt{\lambda / n}$.
* `gap_of_copies_of_one_bit`: without independence the bound fails. When the $n \ge 1$ examples are
  copies of one bit, true with probability $1/2$, the constant algorithm whose loss is the bit is
  $0$-uniformly stable, its gap is $1/2$ on every such sample, and for $n > 1024 \lambda$, with
  $\lambda = 1 + \ln(1/\delta)$, the event of the bound with $\gamma = 0$ and $L = 1$ has
  probability $0$.

**Reading.** The independence of the examples cannot be dropped: for $0 < \delta < 1$ and
$n > 1024 \lambda$, the event of the bound in the example with copies of one fair bit has
probability $0$, less than $1 - \delta$.

## References

* O. Bousquet, Y. Klochkov and N. Zhivotovskiy, *Sharper Bounds for Uniformly Stable Algorithms*,
  COLT 2020, arXiv:1910.07833.
-/

@[expose] public section

namespace CSLibExt.MachineLearning.GeneralizationBounds

open MeasureTheory

section Proofs

variable {𝒵 H : Type*} [MeasurableSpace 𝒵] {n : ℕ} (ν : Measure 𝒵) [IsProbabilityMeasure ν]
  (ℓ : H → 𝒵 → ℝ) (A : (Fin n → 𝒵) → H)

-- replacing one example changes the loss by at most `γ` in both directions
omit [MeasurableSpace 𝒵] in
private lemma abs_loss_update_le {γ : ℝ} (hstab : IsUniformlyStable ℓ A γ) (S : Fin n → 𝒵)
    (i : Fin n) (z' z : 𝒵) : |ℓ (A (Function.update S i z')) z - ℓ (A S) z| ≤ γ := by
  have h1 := hstab S i z' z
  have h2 := hstab (Function.update S i z') i (S i) z
  rw [Function.update_idem, Function.update_eq_self] at h2
  rw [abs_le]
  constructor <;> linarith

-- the loss of a fixed predictor is integrable
private lemma integrable_loss {L : ℝ} (hmeas : Measurable fun p : (Fin n → 𝒵) × 𝒵 => ℓ (A p.1) p.2)
    (hbdd : ∀ S z, ℓ (A S) z ∈ Set.Icc 0 L) (S : Fin n → 𝒵) :
    Integrable (fun z => ℓ (A S) z) ν := by
  refine Integrable.of_bound (C := L) ?_ (Filter.Eventually.of_forall fun z => ?_)
  · exact (hmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (hbdd S z).1]
    exact (hbdd S z).2

-- the risk lies in `[0, L]`
private lemma risk_mem {L : ℝ} (hmeas : Measurable fun p : (Fin n → 𝒵) × 𝒵 => ℓ (A p.1) p.2)
    (hbdd : ∀ S z, ℓ (A S) z ∈ Set.Icc 0 L) (S : Fin n → 𝒵) : risk ℓ ν (A S) ∈ Set.Icc 0 L := by
  constructor
  · exact integral_nonneg fun z => (hbdd S z).1
  · calc risk ℓ ν (A S) ≤ ∫ _z, L ∂ν :=
          integral_mono (integrable_loss ν ℓ A hmeas hbdd S) (integrable_const L)
            fun z => (hbdd S z).2
      _ = L := by simp

-- replacing one example changes the risk by at most `γ`
private lemma abs_risk_update_le {γ L : ℝ}
    (hmeas : Measurable fun p : (Fin n → 𝒵) × 𝒵 => ℓ (A p.1) p.2)
    (hbdd : ∀ S z, ℓ (A S) z ∈ Set.Icc 0 L) (hstab : IsUniformlyStable ℓ A γ) (S : Fin n → 𝒵)
    (i : Fin n) (z' : 𝒵) : |risk ℓ ν (A (Function.update S i z')) - risk ℓ ν (A S)| ≤ γ := by
  unfold risk
  rw [← integral_sub (integrable_loss ν ℓ A hmeas hbdd _) (integrable_loss ν ℓ A hmeas hbdd S)]
  have h := norm_integral_le_of_norm_le_const (μ := ν) (C := γ)
    (f := fun z => ℓ (A (Function.update S i z')) z - ℓ (A S) z)
    (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact abs_loss_update_le ℓ A hstab S i z' z)
  simpa [Real.norm_eq_abs] using h

-- the risk is a measurable function of the sample
private lemma measurable_risk (hmeas : Measurable fun p : (Fin n → 𝒵) × 𝒵 => ℓ (A p.1) p.2) :
    Measurable fun S => risk ℓ ν (A S) :=
  (hmeas.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

-- the integrand of the centred term: risk minus loss at the `i`-th example, with the
-- `i`-th example replaced in the training sample
private noncomputable def centredIntegrand (i : Fin n) (S : Fin n → 𝒵) (z' : 𝒵) : ℝ :=
  risk ℓ ν (A (Function.update S i z')) - ℓ (A (Function.update S i z')) (S i)

-- the centred term `g_i`
private noncomputable def centred (i : Fin n) (S : Fin n → 𝒵) : ℝ :=
  ∫ z', centredIntegrand ν ℓ A i S z' ∂ν

-- measurability of the integrand of `g_i`
private lemma measurable_centredIntegrand
    (hmeas : Measurable fun p : (Fin n → 𝒵) × 𝒵 => ℓ (A p.1) p.2) (i : Fin n) :
    Measurable fun p : (Fin n → 𝒵) × 𝒵 => centredIntegrand ν ℓ A i p.1 p.2 := by
  unfold centredIntegrand
  refine ((measurable_risk ν ℓ A hmeas).comp measurable_update').sub ?_
  exact hmeas.comp (measurable_update'.prodMk ((measurable_pi_apply i).comp measurable_fst))

-- measurability of `g_i`
private lemma measurable_centred (hmeas : Measurable fun p : (Fin n → 𝒵) × 𝒵 => ℓ (A p.1) p.2)
    (i : Fin n) : Measurable (centred ν ℓ A i) :=
  ((measurable_centredIntegrand ν ℓ A hmeas i).stronglyMeasurable.integral_prod_right'
    (ν := ν)).measurable

-- the integrand of `g_i` lies in `[-L, L]`
private lemma abs_centredIntegrand_le {L : ℝ}
    (hmeas : Measurable fun p : (Fin n → 𝒵) × 𝒵 => ℓ (A p.1) p.2)
    (hbdd : ∀ S z, ℓ (A S) z ∈ Set.Icc 0 L) (i : Fin n) (S : Fin n → 𝒵) (z' : 𝒵) :
    |centredIntegrand ν ℓ A i S z'| ≤ L := by
  have h1 := risk_mem ν ℓ A hmeas hbdd (Function.update S i z')
  have h2 := hbdd (Function.update S i z') (S i)
  unfold centredIntegrand
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

-- the integrand of `g_i` is integrable
private lemma integrable_centredIntegrand {L : ℝ}
    (hmeas : Measurable fun p : (Fin n → 𝒵) × 𝒵 => ℓ (A p.1) p.2)
    (hbdd : ∀ S z, ℓ (A S) z ∈ Set.Icc 0 L) (i : Fin n) (S : Fin n → 𝒵) :
    Integrable (centredIntegrand ν ℓ A i S) ν :=
  Integrable.of_bound (C := L)
    ((measurable_centredIntegrand ν ℓ A hmeas i).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z' => by
      rw [Real.norm_eq_abs]; exact abs_centredIntegrand_le ν ℓ A hmeas hbdd i S z')

-- `g_i` lies in `[-L, L]`
private lemma abs_centred_le {L : ℝ}
    (hmeas : Measurable fun p : (Fin n → 𝒵) × 𝒵 => ℓ (A p.1) p.2)
    (hbdd : ∀ S z, ℓ (A S) z ∈ Set.Icc 0 L) (i : Fin n) (S : Fin n → 𝒵) :
    |centred ν ℓ A i S| ≤ L := by
  have h := norm_integral_le_of_norm_le_const (μ := ν) (C := L)
    (f := centredIntegrand ν ℓ A i S)
    (Filter.Eventually.of_forall fun z' => by
      rw [Real.norm_eq_abs]; exact abs_centredIntegrand_le ν ℓ A hmeas hbdd i S z')
  simpa [Real.norm_eq_abs, centred] using h

-- the term of the generalization gap at the `i`-th example is within `2γ` of `g_i`
private lemma term_near_centred {γ L : ℝ}
    (hmeas : Measurable fun p : (Fin n → 𝒵) × 𝒵 => ℓ (A p.1) p.2)
    (hbdd : ∀ S z, ℓ (A S) z ∈ Set.Icc 0 L) (hstab : IsUniformlyStable ℓ A γ) (i : Fin n)
    (S : Fin n → 𝒵) :
    |(risk ℓ ν (A S) - ℓ (A S) (S i)) - centred ν ℓ A i S| ≤ 2 * γ := by
  have hc : risk ℓ ν (A S) - ℓ (A S) (S i) = ∫ _z', (risk ℓ ν (A S) - ℓ (A S) (S i)) ∂ν := by
    simp
  rw [hc, centred, ← integral_sub (integrable_const _)
    (integrable_centredIntegrand ν ℓ A hmeas hbdd i S)]
  have h := norm_integral_le_of_norm_le_const (μ := ν) (C := 2 * γ)
    (f := fun z' => (risk ℓ ν (A S) - ℓ (A S) (S i)) - centredIntegrand ν ℓ A i S z')
    (Filter.Eventually.of_forall fun z' => by
      have h1 := abs_risk_update_le ν ℓ A hmeas hbdd hstab S i z'
      have h2 := abs_loss_update_le ℓ A hstab S i z' (S i)
      rw [Real.norm_eq_abs]
      unfold centredIntegrand
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
  simpa [Real.norm_eq_abs] using h

-- `g_i` changes by at most `2γ` when another example changes
private lemma abs_centred_update_le {γ L : ℝ}
    (hmeas : Measurable fun p : (Fin n → 𝒵) × 𝒵 => ℓ (A p.1) p.2)
    (hbdd : ∀ S z, ℓ (A S) z ∈ Set.Icc 0 L) (hstab : IsUniformlyStable ℓ A γ) (i j : Fin n)
    (hji : j ≠ i) (x : Fin n → 𝒵) (y : 𝒵) :
    |centred ν ℓ A i (Function.update x j y) - centred ν ℓ A i x| ≤ 2 * γ := by
  unfold centred
  rw [← integral_sub (integrable_centredIntegrand ν ℓ A hmeas hbdd i _)
    (integrable_centredIntegrand ν ℓ A hmeas hbdd i x)]
  have h := norm_integral_le_of_norm_le_const (μ := ν) (C := 2 * γ)
    (f := fun z' => centredIntegrand ν ℓ A i (Function.update x j y) z' -
      centredIntegrand ν ℓ A i x z')
    (Filter.Eventually.of_forall fun z' => by
      have hc : Function.update (Function.update x j y) i z' =
          Function.update (Function.update x i z') j y := Function.update_comm hji y z' x
      have hxi : Function.update x j y i = x i := Function.update_of_ne hji.symm y x
      have h1 := abs_risk_update_le ν ℓ A hmeas hbdd hstab (Function.update x i z') j y
      have h2 := abs_loss_update_le ℓ A hstab (Function.update x i z') j y (x i)
      rw [Real.norm_eq_abs]
      unfold centredIntegrand
      rw [hc, hxi]
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
  simpa [Real.norm_eq_abs] using h

-- `g_i` has mean zero over the `i`-th example, whatever the other examples
private lemma integral_centred_update {L : ℝ}
    (hmeas : Measurable fun p : (Fin n → 𝒵) × 𝒵 => ℓ (A p.1) p.2)
    (hbdd : ∀ S z, ℓ (A S) z ∈ Set.Icc 0 L) (i : Fin n) (S : Fin n → 𝒵) :
    ∫ z, centred ν ℓ A i (Function.update S i z) ∂ν = 0 := by
  have he : ∀ z, centred ν ℓ A i (Function.update S i z) =
      ∫ z', (risk ℓ ν (A (Function.update S i z')) - ℓ (A (Function.update S i z')) z) ∂ν := by
    intro z
    simp only [centred, centredIntegrand, Function.update_idem, Function.update_self]
  simp only [he]
  have hu : Measurable fun z : 𝒵 => Function.update S i z :=
    measurable_update'.comp (measurable_const.prodMk measurable_id)
  have hF : Measurable fun q : 𝒵 × 𝒵 =>
      risk ℓ ν (A (Function.update S i q.2)) - ℓ (A (Function.update S i q.2)) q.1 :=
    ((measurable_risk ν ℓ A hmeas).comp (hu.comp measurable_snd)).sub
      (hmeas.comp ((hu.comp measurable_snd).prodMk measurable_fst))
  have hint : Integrable (Function.uncurry fun z z' =>
      risk ℓ ν (A (Function.update S i z')) - ℓ (A (Function.update S i z')) z) (ν.prod ν) := by
    refine Integrable.of_bound (C := L) hF.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => ?_)
    have h1 := risk_mem ν ℓ A hmeas hbdd (Function.update S i q.2)
    have h2 := hbdd (Function.update S i q.2) q.1
    simp only [Function.uncurry, Real.norm_eq_abs]
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  rw [integral_integral_swap hint]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z' => ?_)
  dsimp only [Pi.zero_apply]
  rw [integral_sub (integrable_const _) (integrable_loss ν ℓ A hmeas hbdd _)]
  simp [risk]

-- `g_i` has conditional mean zero given the other examples
private lemma condExp_compl_centred {L : ℝ}
    (hmeas : Measurable fun p : (Fin n → 𝒵) × 𝒵 => ℓ (A p.1) p.2)
    (hbdd : ∀ S z, ℓ (A S) z ∈ Set.Icc 0 L) (i : Fin n) :
    condExp (MeasurableSpace.comap
        (fun z : Fin n → 𝒵 => fun j : {j : Fin n // j ≠ i} => z j) inferInstance)
      (Measure.pi fun _ : Fin n => ν) (centred ν ℓ A i) =ᵐ[Measure.pi fun _ : Fin n => ν] 0 := by
  have hproj : Measurable fun z : Fin n → 𝒵 => fun j : {j : Fin n // j ≠ i} => z j :=
    Measurable.of_eval fun j => measurable_pi_apply (j : Fin n)
  have hm := hproj.comap_le
  have hint : Integrable (centred ν ℓ A i) (Measure.pi fun _ : Fin n => ν) :=
    Integrable.of_bound (C := L) (measurable_centred ν ℓ A hmeas i).aestronglyMeasurable
      (Filter.Eventually.of_forall fun S => by
        rw [Real.norm_eq_abs]; exact abs_centred_le ν ℓ A hmeas hbdd i S)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hint (fun s _ _ => integrableOn_zero)
    (fun s hs _ => ?_) stronglyMeasurable_zero.aestronglyMeasurable).symm
  obtain ⟨t, ht, rfl⟩ := hs
  simp only [integral_zero]
  set proj := fun z : Fin n → 𝒵 => fun j : {j : Fin n // j ≠ i} => z j with hprojdef
  set g := centred ν ℓ A i with hg
  have hgm : Measurable g := measurable_centred ν ℓ A hmeas i
  have hsP : MeasurableSet (proj ⁻¹' t) := hproj ht
  rw [← integral_indicator hsP, ← map_update_prod_pi ν i,
    integral_map measurable_update'.aemeasurable (hgm.indicator hsP).aestronglyMeasurable]
  -- the event does not depend on the `i`-th example
  have hinv : ∀ (S : Fin n → 𝒵) (z : 𝒵), proj (Function.update S i z) = proj S := by
    intro S z
    funext j
    exact Function.update_of_ne j.2 z S
  have hpt : (fun p : (Fin n → 𝒵) × 𝒵 => (proj ⁻¹' t).indicator g (Function.update p.1 i p.2)) =
      (Prod.fst ⁻¹' (proj ⁻¹' t)).indicator (fun p => g (Function.update p.1 i p.2)) := by
    funext p
    have hmem : Function.update p.1 i p.2 ∈ proj ⁻¹' t ↔ p ∈ Prod.fst ⁻¹' (proj ⁻¹' t) := by
      change proj (Function.update p.1 i p.2) ∈ t ↔ proj p.1 ∈ t
      rw [hinv]
    by_cases hp : p ∈ Prod.fst ⁻¹' (proj ⁻¹' t)
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (hmem.2 hp)]
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (fun h => hp (hmem.1 h))]
  have hmeas2 : Measurable ((Prod.fst ⁻¹' (proj ⁻¹' t)).indicator
      (fun p : (Fin n → 𝒵) × 𝒵 => g (Function.update p.1 i p.2))) :=
    (hgm.comp measurable_update').indicator (measurable_fst hsP)
  have hint2 : Integrable ((Prod.fst ⁻¹' (proj ⁻¹' t)).indicator
      (fun p : (Fin n → 𝒵) × 𝒵 => g (Function.update p.1 i p.2)))
      ((Measure.pi fun _ : Fin n => ν).prod ν) := by
    refine Integrable.of_bound (C := L) hmeas2.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [Real.norm_eq_abs]
    exact abs_centred_le ν ℓ A hmeas hbdd i _
  rw [hpt, integral_prod _ hint2]
  refine (integral_eq_zero_of_ae (Filter.Eventually.of_forall fun S => ?_)).symm
  dsimp only [Pi.zero_apply]
  by_cases hS : S ∈ proj ⁻¹' t
  · have hS' : ∀ z : 𝒵, (S, z) ∈ Prod.fst ⁻¹' (proj ⁻¹' t) := fun z => hS
    simp only [Set.indicator_of_mem (hS' _)]
    exact integral_centred_update ν ℓ A hmeas hbdd i S
  · have hS' : ∀ z : 𝒵, (S, z) ∉ Prod.fst ⁻¹' (proj ⁻¹' t) := fun z => hS
    simp only [Set.indicator_of_notMem (hS' _), integral_zero]


-- the empirical risk lies in `[0, L]`
omit [MeasurableSpace 𝒵] in
private lemma empiricalRisk_mem [NeZero n] {L : ℝ} (hbdd : ∀ S z, ℓ (A S) z ∈ Set.Icc 0 L)
    (S : Fin n → 𝒵) : empiricalRisk ℓ S (A S) ∈ Set.Icc 0 L := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  unfold empiricalRisk
  constructor
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (hbdd S (S i)).1)
  · calc (1 / n : ℝ) * ∑ i, ℓ (A S) (S i) ≤ (1 / n : ℝ) * ∑ _i : Fin n, L :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hbdd S (S i)).2)
            (by positivity)
      _ = L := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp

-- the generalization gap is within `2γ` of the average of the centred terms
private lemma gap_near_average [NeZero n] {γ L : ℝ}
    (hmeas : Measurable fun p : (Fin n → 𝒵) × 𝒵 => ℓ (A p.1) p.2)
    (hbdd : ∀ S z, ℓ (A S) z ∈ Set.Icc 0 L) (hstab : IsUniformlyStable ℓ A γ)
    (S : Fin n → 𝒵) :
    |(risk ℓ ν (A S) - empiricalRisk ℓ S (A S)) - (∑ i, centred ν ℓ A i S) / n| ≤ 2 * γ := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have he : (risk ℓ ν (A S) - empiricalRisk ℓ S (A S)) - (∑ i, centred ν ℓ A i S) / n =
      (∑ i, ((risk ℓ ν (A S) - ℓ (A S) (S i)) - centred ν ℓ A i S)) / n := by
    unfold empiricalRisk
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [he, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  calc |∑ i, ((risk ℓ ν (A S) - ℓ (A S) (S i)) - centred ν ℓ A i S)|
      ≤ ∑ i, |(risk ℓ ν (A S) - ℓ (A S) (S i)) - centred ν ℓ A i S| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, 2 * γ :=
        Finset.sum_le_sum fun i _ => term_near_centred ν ℓ A hmeas hbdd hstab i S
    _ = 2 * γ * n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

omit [MeasurableSpace 𝒵] in
-- the ceiling of `log₂ n` is at most `3 ln n` for `n ≥ 2`
private lemma clog_le_three_mul_log (hn : 2 ≤ n) : (Nat.clog 2 n : ℝ) ≤ 3 * Real.log n := by
  have hlt := Nat.pow_pred_clog_lt_self 2 (show 1 < n by omega)
  have hpos : 1 ≤ Nat.clog 2 n := Nat.succ_le_of_lt (Nat.clog_pos (by norm_num) (by omega))
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlt' : ((2 : ℝ) ^ (Nat.clog 2 n).pred) < n := by exact_mod_cast hlt
  have hlog := Real.log_lt_log (by positivity) hlt'
  rw [Real.log_pow] at hlog
  have hpred : ((Nat.clog 2 n).pred : ℝ) = Nat.clog 2 n - 1 := by
    rw [Nat.pred_eq_sub_one, Nat.cast_sub hpos, Nat.cast_one]
  rw [hpred] at hlog
  have hl2 := Real.log_two_gt_d9
  have hln : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hnR
  nlinarith

-- the tail threshold divided by the sample size
private lemma threshold_div {m γ c L x E R2 q sn : ℝ} (hm : 0 < m) (hsn : sn * sn = m) :
    E * ((12 * R2 * m * (2 * γ) * c) * (2 * x) + (4 * L * sn) * (R2 * (sn * q))) / m =
      E * (48 * R2 * γ * c * x + 4 * R2 * L * q) := by
  rw [div_eq_iff hm.ne', ← hsn]
  ring

-- the numerical constants `600` and `16`
private lemma constants_le {γ L c x l E R2 q : ℝ} (hγ : 0 ≤ γ) (hL : 0 ≤ L) (hc3 : c ≤ 3 * l)
    (hl : 0.69 ≤ l) (hx1 : 1 ≤ x) (hq : 0 ≤ q) (hE0 : 0 < E) (hE1 : E < 2.7183)
    (hR0 : 0 < R2) (hR1 : R2 < 1.4143) :
    E * (48 * R2 * γ * c * x + 4 * R2 * L * q) + 2 * γ ≤ 600 * γ * l * x + 16 * L * q := by
  have hER : E * R2 ≤ 3.85 := by nlinarith
  have hγx : 0 ≤ γ * x := mul_nonneg hγ (by linarith)
  have h1 : E * (48 * R2 * γ * c * x) ≤ 555 * γ * l * x := by
    have hc' : γ * c * x ≤ γ * (3 * l) * x := by
      have := mul_le_mul_of_nonneg_left hc3 hγx
      nlinarith
    have hl0 : 0 ≤ γ * (3 * l) * x := by
      have : 0 ≤ l := by linarith
      positivity
    have hER0 : 0 ≤ E * R2 := by positivity
    calc E * (48 * R2 * γ * c * x) = 48 * (E * R2) * (γ * c * x) := by ring
      _ ≤ 48 * (E * R2) * (γ * (3 * l) * x) :=
          mul_le_mul_of_nonneg_left hc' (by positivity)
      _ ≤ 48 * 3.85 * (γ * (3 * l) * x) := mul_le_mul_of_nonneg_right (by linarith) hl0
      _ ≤ 555 * γ * l * x := by nlinarith
  have h2 : E * (4 * R2 * L * q) ≤ 16 * L * q := by
    have hLq : 0 ≤ L * q := mul_nonneg hL hq
    calc E * (4 * R2 * L * q) = 4 * (E * R2) * (L * q) := by ring
      _ ≤ 4 * 3.85 * (L * q) := mul_le_mul_of_nonneg_right (by linarith) hLq
      _ ≤ 16 * L * q := by nlinarith
  have h3 : 2 * γ ≤ 45 * γ * l * x := by
    have hlx : 2 ≤ 45 * (l * x) := by nlinarith
    nlinarith
  nlinarith

end Proofs

/-- **For an i.i.d. sample of $n \ge 1$ examples, a loss with values in $[0, L]$ and a measurable
profile, a $\gamma$-uniformly stable algorithm $A$, $\delta > 0$ and $\lambda = 1 + \ln(1/\delta)$:
with probability at least $1 - \delta$,
$|R(A(S)) - \hat R_S(A(S))| \le 600 \gamma \lambda \ln n + 16 L \sqrt{\lambda / n}$.** The signed
difference $R(A(S)) - \hat R_S(A(S))$ is within $2\gamma$ of the average of the terms
$g_i(S) = E_{z'}[R(A(S^{(i)})) - \ell(A(S^{(i)}), Z_i)]$, where $S^{(i)}$ is $S$ with its $i$-th
example replaced by $z'$. These terms lie in $[-L, L]$, have conditional mean $0$ given the other
examples and change by at most $2\gamma$ when another example changes, so the moment inequality for
weakly correlated sums bounds the $L^p$ norm of their sum by
$24 \sqrt2 \, p n \gamma \lceil \log_2 n \rceil + 4 L \sqrt{pn}$ for $p \ge 2$, and the
moment-to-tail bound gives the probability. Let $\nu$ be a probability law on the example space,
$n \ge 1$, and $S = (Z_1, \dots, Z_n)$ with law $\nu^{\otimes n}$. Let $\ell$ be a loss and $A$ an
algorithm with $\ell(A(S), z) \in [0, L]$ for all $S$ and $z$ and $(S, z) \mapsto \ell(A(S), z)$
measurable, and let $A$ be $\gamma$-uniformly stable. Let $R(h) = E_{z \sim \nu}[\ell(h, z)]$ be the
risk, $\hat R_S(h) = \frac1n \sum_i \ell(h, Z_i)$ the empirical risk, $\delta > 0$ and
$\lambda = 1 + \ln(1/\delta)$. Square roots of negative numbers are read as $0$; then the
probability that $|R(A(S)) - \hat R_S(A(S))| \le 600 \gamma \lambda \ln n + 16 L \sqrt{\lambda / n}$
is at least $1 - \delta$.

Source: the bound up to absolute constants for $0 < \delta < 1$ and its proof by decomposition into
weakly correlated summands and passage from moments to tails are, in substance, in O. Bousquet, Y.
Klochkov and N. Zhivotovskiy, *Sharper Bounds for Uniformly Stable Algorithms*, COLT 2020,
arXiv:1910.07833. Derived here: the constants $600$ and $16$ and the case $\delta \ge 1$. -/
theorem highProbability_generalization_of_uniformlyStable {𝒵 H : Type*} [MeasurableSpace 𝒵]
    {n : ℕ} [NeZero n] (ν : Measure 𝒵) [IsProbabilityMeasure ν] (ℓ : H → 𝒵 → ℝ)
    (A : (Fin n → 𝒵) → H) (γ L δ : ℝ) (hδ : 0 < δ)
    (hmeas : Measurable fun p : (Fin n → 𝒵) × 𝒵 => ℓ (A p.1) p.2)
    (hbdd : ∀ S z, ℓ (A S) z ∈ Set.Icc 0 L) (hstab : IsUniformlyStable ℓ A γ) :
    1 - δ ≤ (Measure.pi fun _ : Fin n => ν).real
      {S | |risk ℓ ν (A S) - empiricalRisk ℓ S (A S)| ≤
        600 * γ * Real.log n * (1 + Real.log (1 / δ)) +
          16 * L * √((1 + Real.log (1 / δ)) / n)} := by
  set P : Measure (Fin n → 𝒵) := Measure.pi fun _ : Fin n => ν with hP
  set x : ℝ := 1 + Real.log (1 / δ) with hx
  have hnpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure ν
  have hL : 0 ≤ L := ((hbdd (fun _ => z₀) z₀).1).trans (hbdd (fun _ => z₀) z₀).2
  have hγ : 0 ≤ γ := by
    have h := hstab (fun _ => z₀) ⟨0, hnpos⟩ z₀ z₀
    rw [Function.update_eq_self] at h
    linarith
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · linarith [measureReal_nonneg (μ := P) (s := {S | |risk ℓ ν (A S) - empiricalRisk ℓ S (A S)| ≤
      600 * γ * Real.log n * x + 16 * L * √(x / n)})]
  have hx1 : 1 ≤ x := by
    have : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
    linarith
  -- every sample has a gap at most `L`
  have hgapL : ∀ S, |risk ℓ ν (A S) - empiricalRisk ℓ S (A S)| ≤ L := fun S => by
    have h1 := risk_mem ν ℓ A hmeas hbdd S
    have h2 := empiricalRisk_mem ℓ A hbdd S
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hq0 : 0 ≤ √(x / n) := Real.sqrt_nonneg _
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hnpos) with hn1 | hn2
  · -- one example
    have hn1' : (n : ℝ) = 1 := by exact_mod_cast hn1.symm
    have hset : {S | |risk ℓ ν (A S) - empiricalRisk ℓ S (A S)| ≤
        600 * γ * Real.log n * x + 16 * L * √(x / n)} = Set.univ := by
      refine Set.eq_univ_of_forall fun S => ?_
      have hs : 1 ≤ √(x / 1) := by rw [div_one]; exact Real.one_le_sqrt.2 hx1
      change _ ≤ _
      rw [hn1', Real.log_one]
      have h16 : 16 * L ≤ 16 * L * √(x / 1) := by nlinarith
      nlinarith [hgapL S]
    rw [hset, probReal_univ]
    linarith
  have hn2' : 2 ≤ n := hn2
  -- the moment bound for the sum of the centred terms
  set c : ℝ := (Nat.clog 2 n : ℝ) with hc
  set a : ℝ := 12 * √2 * n * (2 * γ) * c with ha
  set b : ℝ := 4 * L * √n with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hmoment : ∀ p : ℝ, 2 ≤ p → eLpNorm (fun S => ∑ i, centred ν ℓ A i S) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (a * p + b * √p) := by
    intro p hp
    have h := ProbabilityTheory.eLpNorm_sum_le_of_weakly_correlated (fun _ : Fin n => ν)
      (centred ν ℓ A) (measurable_centred ν ℓ A hmeas)
      (fun i => Integrable.of_bound (C := L) (measurable_centred ν ℓ A hmeas i).aestronglyMeasurable
        (Filter.Eventually.of_forall fun S => by
          rw [Real.norm_eq_abs]; exact abs_centred_le ν ℓ A hmeas hbdd i S))
      L (2 * γ) hL (by positivity)
      (fun i => by
        have h := ae_bdd_abs_condExp_of_ae_bdd_abs (R := L) (m := MeasurableSpace.comap
          (fun z : Fin n → 𝒵 => z i) inferInstance) (μ := P) (f := centred ν ℓ A i)
          (Filter.Eventually.of_forall fun S => abs_centred_le ν ℓ A hmeas hbdd i S)
        exact h)
      (fun i => condExp_compl_centred ν ℓ A hmeas hbdd i)
      (fun i j hji x y => abs_centred_update_le ν ℓ A hmeas hbdd hstab i j hji x y) p hp
    refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [Real.sqrt_mul (by linarith : (0 : ℝ) ≤ p)]
    ring
  have htail := (ProbabilityTheory.mixedMomentGrowth_tail_le P (fun S => ∑ i, centred ν ℓ A i S)
    a b 2 ha0 hb0 (by norm_num) hmoment δ hδ).2
  refine htail.trans (measureReal_mono ?_)
  intro S hS
  simp only [Set.mem_ofPred_eq] at hS ⊢
  have hgap := gap_near_average ν ℓ A hmeas hbdd hstab S
  have hlogx : Real.log (Real.exp 1 / δ) = x := by
    rw [Real.log_div (Real.exp_pos 1).ne' hδ.ne', Real.log_exp, hx, one_div, Real.log_inv]
    ring
  rw [hlogx] at hS
  set Y := ∑ i, centred ν ℓ A i S with hY
  set E := Real.exp 1 with hE
  set R2 := √2 with hR2
  set q := √(x / n) with hq
  have hE0 : 0 < E := Real.exp_pos 1
  have hE1 : E < 2.7183 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hR20 : 0 < R2 := by positivity
  have hR21 : R2 < 1.4143 := by
    rw [hR2, Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsx : √(max 2 x) ≤ R2 * √x := by
    rw [hR2, ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (max_le (by linarith) (by linarith))
  have hpδ : max 2 x ≤ 2 * x := max_le (by linarith) (by linarith)
  have hsxq : √x = √n * q := by
    rw [hq, Real.sqrt_div (by linarith), mul_div_cancel₀ _ (Real.sqrt_pos.2 hnR).ne']
  have hsn : √(n : ℝ) * √n = n := Real.mul_self_sqrt hnR.le
  -- the tail threshold divided by `n`
  have hY : |Y| ≤ E * (a * (2 * x) + b * (R2 * √x)) :=
    hS.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hpδ ha0)
      (mul_le_mul_of_nonneg_left hsx hb0)) hE0.le)
  have hthr : E * (a * (2 * x) + b * (R2 * √x)) / n =
      E * (48 * R2 * γ * c * x + 4 * R2 * L * q) := by
    rw [hsxq, ha, hb]
    exact threshold_div hnR hsn
  have hgap2 : |risk ℓ ν (A S) - empiricalRisk ℓ S (A S)| ≤ |Y| / n + 2 * γ := by
    have h1 := abs_sub_abs_le_abs_sub (risk ℓ ν (A S) - empiricalRisk ℓ S (A S)) (Y / n)
    rw [abs_div, abs_of_pos hnR] at h1
    linarith
  have hYn : |Y| / n ≤ E * (48 * R2 * γ * c * x + 4 * R2 * L * q) := by
    rw [← hthr]
    exact div_le_div_of_nonneg_right hY hnR.le
  -- numerical constants
  have hc3 : c ≤ 3 * Real.log n := clog_le_three_mul_log hn2'
  have hlog2 : 0.69 ≤ Real.log n := by
    have := Real.log_two_gt_d9
    have : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn2')
    linarith
  have hfin := constants_le hγ hL hc3 hlog2 hx1 (Real.sqrt_nonneg (x / n)) hE0 hE1 hR20 hR21
  calc |risk ℓ ν (A S) - empiricalRisk ℓ S (A S)| ≤ |Y| / n + 2 * γ := hgap2
    _ ≤ E * (48 * R2 * γ * c * x + 4 * R2 * L * q) + 2 * γ := by linarith
    _ ≤ 600 * γ * Real.log n * x + 16 * L * q := hfin


/-- **Without independence the bound fails: when the $n \ge 1$ examples are copies of one bit, true
with probability $1/2$, the constant algorithm whose loss is the bit is $0$-uniformly stable, its
gap is $1/2$ on every such sample, and for $n > 1024 \lambda$, with $\lambda = 1 + \ln(1/\delta)$,
the event of the bound with $\gamma = 0$ and $L = 1$ has probability $0$.** The risk is $1/2$, the
empirical risk of a sample of copies is $0$ or $1$, and the bound $16 \sqrt{\lambda / n}$ is below
$1/2$. With the conventions $1/0 = 0$, $\ln 0 = 0$, $\ln x = \ln |x|$ for $x < 0$, and square roots
of negative numbers read as $0$, let $\nu$ be a probability law on the bits with
$\nu(\{\text{true}\}) = 1/2$, $n \ge 1$, and $\delta$ a real number with $1024 \lambda < n$, where
$\lambda = 1 + \ln(1/\delta)$. Let the loss of the single predictor at a bit $z$ be $1$ if $z$ is
true and $0$ otherwise, let $A$ be the constant algorithm, and let the sample be $(b, \dots, b)$
with $b \sim \nu$. Then:

1. $A$ is $0$-uniformly stable;
2. $|R - \hat R_S| = 1/2$ for every sample $S = (b, \dots, b)$;
3. the law of $(b, \dots, b)$ gives probability $0$ to the event
   $|R - \hat R_S| \le 600 \cdot 0 \cdot \lambda \ln n + 16 \cdot 1 \cdot \sqrt{\lambda / n}$.

Source: derived here. -/
theorem gap_of_copies_of_one_bit {n : ℕ} [NeZero n] (ν : Measure Bool) [IsProbabilityMeasure ν]
    (hν : ν.real {true} = 1 / 2) {δ : ℝ} (hn : 1024 * (1 + Real.log (1 / δ)) < n) :
    IsUniformlyStable (fun (_ : Unit) (z : Bool) => (z.toNat : ℝ)) (fun _ : Fin n → Bool => ()) 0 ∧
    (∀ b : Bool, |risk (fun (_ : Unit) (z : Bool) => (z.toNat : ℝ)) ν () -
      empiricalRisk (fun (_ : Unit) (z : Bool) => (z.toNat : ℝ)) (fun _ : Fin n => b) ()| = 1 / 2) ∧
    (ν.map fun b : Bool => fun _ : Fin n => b).real
      {S | |risk (fun (_ : Unit) (z : Bool) => (z.toNat : ℝ)) ν () -
          empiricalRisk (fun (_ : Unit) (z : Bool) => (z.toNat : ℝ)) S ()| ≤
        600 * 0 * Real.log n * (1 + Real.log (1 / δ)) +
          16 * 1 * √((1 + Real.log (1 / δ)) / n)} = 0 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hrisk : risk (fun (_ : Unit) (z : Bool) => (z.toNat : ℝ)) ν () = 1 / 2 := by
    unfold risk
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp [hν]
  have hemp : ∀ b : Bool,
      empiricalRisk (fun (_ : Unit) (z : Bool) => (z.toNat : ℝ)) (fun _ : Fin n => b) () =
        b.toNat := by
    intro b
    unfold empiricalRisk
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hgap : ∀ b : Bool, |risk (fun (_ : Unit) (z : Bool) => (z.toNat : ℝ)) ν () -
      empiricalRisk (fun (_ : Unit) (z : Bool) => (z.toNat : ℝ)) (fun _ : Fin n => b) ()| =
        1 / 2 := by
    intro b
    rw [hrisk, hemp]
    cases b <;> norm_num [abs_of_neg]
  refine ⟨fun S i z' z => by simp, hgap, ?_⟩
  rw [map_measureReal_apply (measurable_of_finite _) (Set.to_countable _).measurableSet]
  have hsmall : 16 * 1 * √((1 + Real.log (1 / δ)) / n) < 1 / 2 := by
    have : √((1 + Real.log (1 / δ)) / n) < 1 / 32 := by
      rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ hnR]
      linarith
    linarith
  have hempty : (fun b : Bool => fun _ : Fin n => b) ⁻¹'
      {S | |risk (fun (_ : Unit) (z : Bool) => (z.toNat : ℝ)) ν () -
          empiricalRisk (fun (_ : Unit) (z : Bool) => (z.toNat : ℝ)) S ()| ≤
        600 * 0 * Real.log n * (1 + Real.log (1 / δ)) +
          16 * 1 * √((1 + Real.log (1 / δ)) / n)} = ∅ := by
    ext b
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    rw [hgap b]
    linarith
  rw [hempty, measureReal_empty]

end CSLibExt.MachineLearning.GeneralizationBounds
