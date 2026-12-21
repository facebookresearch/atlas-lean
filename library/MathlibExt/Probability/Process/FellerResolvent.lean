/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.SemilinearFlow.Interface
public import MathlibExt.Probability.PositiveOperatorKernel
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Discounted resolvents in the natural filtration of a compact-state Feller process -/

public section

open MeasureTheory Filter Real Set
open scoped NNReal Topology
open MathlibExt.Probability.PositiveOperatorKernel
open MathlibExt.Analysis.PDE.SemilinearFlow (IsC0Semigroup)

namespace ProbabilityTheory

variable {E : Type*} [MetricSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
local notation "V" => C(E, ℝ)
local notation "Op" => V →P[ℝ] V

-- After applying the transition operator, discounting a further s units leaves a tail integral.
omit [MeasurableSpace E] [BorelSpace E] in
private lemma resolvent_tail (T : ℝ≥0 → Op)
    (hsem : IsC0Semigroup (fun t ↦ (T t).toContinuousLinearMap))
    {r : ℝ} (f : V) (s : ℝ≥0) :
    let H := fun u : ℝ ↦ exp (-r * u) • T u.toNNReal f
    IntegrableOn H (Ioi 0) → exp (-r * s) • T s (∫ u in Ioi (0 : ℝ), H u) =
      ∫ v in Ioi (s : ℝ), H v := by
  intro H hI
  let L := (T s).toContinuousLinearMap
  have he (u : ℝ) (hu : 0 < u) : exp (-r * s) • L (H u) = H ((s : ℝ) + u) := by
    change exp (-r * s) • T s (exp (-r * u) • T u.toNNReal f) = _
    have hadd : T s (T u.toNNReal f) = T (s + u.toNNReal) f :=
      congrArg (fun L : V →L[ℝ] V ↦ L f) (hsem.map_add s u.toNNReal).symm
    rw [map_smul, smul_smul, ← exp_add, ← mul_add, hadd]
    have htime : ((s : ℝ) + u).toNNReal = s + u.toNNReal := by
      rw [Real.toNNReal_add (show 0 ≤ (s : ℝ) from s.2) hu.le, Real.toNNReal_coe]
    simp [H, htime]
  change exp (-r * s) • L _ = _
  rw [← L.integral_comp_comm hI, ← integral_smul]
  have shift := (measurePreserving_add_left volume (s : ℝ)).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft (s : ℝ)).measurableEmbedding H (Ioi (s : ℝ))
  rw [preimage_const_add_Ioi, sub_self] at shift
  exact (setIntegral_congr_fun measurableSet_Ioi (fun u hu ↦ he u hu)).trans shift

/-- **Discounted resolvents of a compact-state Feller process are bounded supermartingales.**
Let $T$ be a strongly continuous semigroup of positive unital contractions on the real continuous
functions of a compact metric space. Let $X$ be a Markov process with these transition kernels,
under any initial law, with its natural filtration. For $f\ge0$ continuous and $r>0$, the
resolvent $R_rf=\int_0^\infty e^{-ru}T_uf\,du$ converges in the supremum norm and satisfies
$\|R_rf\|_\infty\le\|f\|_\infty/r$. The process $e^{-rt}R_rf(X_t)$ is a supermartingale,
bounded between zero and $\|f\|_\infty/r$ at every time.

Source: R. Dong, *Feller Processes and Semigroups* (Berkeley Stat 205B, 2003),
[Lecture 27, Definition 27.10 and Lemma 27.11, p. 5](https://www.stat.berkeley.edu/~pitman/s205s03/lecture27.pdf#page=5),
for the resolvent supermartingale under any initial law. The supremum-norm estimate is explicit
here on a compact state space. -/
theorem discounted_resolvent_supermartingale {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (T : ℝ≥0 → Op)
    (hunit : ∀ t, T t 1 = 1) (hsem : IsC0Semigroup fun t ↦ (T t).toContinuousLinearMap)
    (hc : ∀ t g, ‖T t g‖ ≤ ‖g‖)
    (X : ℝ≥0 → Ω → E) (hX : ∀ t, StronglyMeasurable (X t))
    (hmarkov : ∀ (s t : ℝ≥0) (g : V),
      P[fun ω ↦ g (X (s + t) ω) | (Filtration.natural X hX) s] =ᵐ[P]
        fun ω ↦ ∫ y, g y ∂markovKernelOfPositiveOperator (T t) (hunit t) (X s ω))
    {r : ℝ} (hr : 0 < r) (f : V) (hf : 0 ≤ f) :
    let H := fun u : ℝ ↦ exp (-r * u) • T u.toNNReal f
    let R := ∫ u in Ioi (0 : ℝ), H u
    let Y := fun (t : ℝ≥0) ω ↦ exp (-r * t) * R (X t ω)
    IntegrableOn H (Ioi 0) ∧ ‖R‖ ≤ ‖f‖ / r ∧
      (∀ t ω, Y t ω ∈ Icc 0 (‖f‖ / r)) ∧ Supermartingale Y (Filtration.natural X hX) P := by
  intro H R Y
  have hdom (u : ℝ) : ‖H u‖ ≤ exp (-r * u) * ‖f‖ := by
    dsimp only [H]; rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (hc ..) (exp_pos _).le
  have hi := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0).mul_const ‖f‖
  have hH : Continuous H := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
    ((hsem.continuous_apply f).comp continuous_real_toNNReal)
  have hI : IntegrableOn H (Ioi 0) := hi.mono' hH.stronglyMeasurable.aestronglyMeasurable
    (ae_of_all _ hdom)
  have hnorm : ‖R‖ ≤ ‖f‖ / r := by
    apply (norm_integral_le_of_norm_le hi (ae_of_all _ hdom)).trans_eq
    rw [integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr hr)]; simp; ring
  have hnn (u : ℝ) (x : E) : 0 ≤ H u x := mul_nonneg (exp_pos _).le
    (ContinuousMap.le_def.mp ((T u.toNNReal).map_nonneg hf) x)
  have hR (x : E) : 0 ≤ R x := by
    dsimp only [R]; rw [ContinuousMap.integral_apply hI]; exact integral_nonneg (fun u ↦ hnn u x)
  have htail (s : ℝ≥0) (x : E) : exp (-r * s) * T s R x ≤ R x := by
    have ht := congrArg (fun g : V ↦ g x) (resolvent_tail T hsem f s hI)
    change exp (-r * s) * T s R x = (∫ u in Ioi (s : ℝ), H u) x at ht
    have hsub : Ioi (s : ℝ) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi s.2
    apply (ht.trans (ContinuousMap.integral_apply (hI.mono_set hsub) x)).trans_le
    apply LE.le.trans_eq _ (ContinuousMap.integral_apply hI x).symm
    have hIx : IntegrableOn (fun u ↦ H u x) (Ioi 0) :=
      (ContinuousMap.evalCLM (M := ℝ) ℝ x).integrable_comp hI
    exact setIntegral_mono_set hIx
      (ae_of_all _ fun u ↦ hnn u x) (ae_of_all _ fun _ hu ↦ hsub hu)
  have hbound (t : ℝ≥0) (ω : Ω) : Y t ω ∈ Icc 0 (‖f‖ / r) := by
    refine ⟨mul_nonneg (exp_pos _).le (hR _), ?_⟩
    exact (mul_le_of_le_one_left (hR _) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) t.2))).trans
        ((le_abs_self _).trans ((R.norm_coe_le_norm _).trans hnorm))
  refine ⟨hI, hnorm, hbound, fun t ↦ (R.continuous.comp_stronglyMeasurable
    (Filtration.stronglyAdapted_natural hX t)).const_mul _, ?_, ?_⟩
  · intro i j hij
    obtain ⟨d, rfl⟩ := exists_add_of_le hij
    have hcond := condExp_smul (μ := P) (exp (-r * ((i + d : ℝ≥0) : ℝ)))
      (fun ω ↦ R (X (i + d) ω)) ((Filtration.natural X hX) i)
    filter_upwards [hcond, hmarkov i d R] with ω hmul hK
    change P[exp (-r * ((i + d : ℝ≥0) : ℝ)) • (fun ω ↦ R (X (i + d) ω)) |
      (Filtration.natural X hX) i] ω ≤ _
    rw [hmul]; change exp (-r * ((i + d : ℝ≥0) : ℝ)) * _ ≤ _
    rw [hK, integral_markovKernelOfPositiveOperator, NNReal.coe_add, mul_add, exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (htail d (X i ω)) (exp_pos _).le
  · intro t
    exact (integrable_const (‖f‖ / r)).mono'
      ((R.continuous.comp_stronglyMeasurable (hX t)).const_mul _).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ (Real.norm_of_nonneg (hbound t ω).1).le.trans (hbound t ω).2)

end ProbabilityTheory
