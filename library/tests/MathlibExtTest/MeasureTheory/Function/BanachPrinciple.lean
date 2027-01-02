/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import MathlibExt.MeasureTheory.Function.BanachPrinciple

/-!
# Tests for the Banach principle for almost everywhere convergence

For `1 ≤ p < ∞`, pointwise domination by the identity implies the maximal weak type bound for
operators on `L^p`. The main
results are applied to truncations on `L^p`, to operators on `L^∞` assumed to satisfy the
hypotheses, and to sequences of linear maps into functions.
-/

open Filter MeasureTheory Set MetaMathlibExt
open scoped ENNReal NNReal Topology

namespace MathlibExtTest.MeasureTheory.Function.BanachPrinciple

variable {X : Type*} {mX : MeasurableSpace X} {μ : Measure X}

/-! ### For `1 ≤ p < ∞`, domination by the identity on `L^p` gives the maximal weak type bound -/

section Dominated

variable {ι F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞} [Fact (1 ≤ p)]

-- Operators on `L^p`, for `1 ≤ p < ∞`, with `‖T i f x‖ ≤ ‖f x‖` satisfy the weak type bound with
-- constant `1` and exponent `p`.
lemma hasMaximalWeakTypeBound_of_le (hp : p ≠ ∞) {T : ι → Lp F p μ → X → F}
    (hT : ∀ i f x, ‖T i f x‖ₑ ≤ ‖f x‖ₑ) : HasMaximalWeakTypeBound T 1 p.toReal μ := by
  intro f s hs
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hs' : (s : ℝ≥0∞) ≠ 0 := by exact_mod_cast hs.ne'
  calc μ {x | (s : ℝ≥0∞) < ⨆ i, ‖T i f x‖ₑ}
      ≤ μ {x | (s : ℝ≥0∞) ≤ ‖f x‖ₑ} :=
        measure_mono fun x hx ↦ hx.le.trans (iSup_le fun i ↦ hT i f x)
    _ ≤ (s : ℝ≥0∞)⁻¹ ^ p.toReal * eLpNorm f p μ ^ p.toReal :=
        meas_ge_le_mul_pow_eLpNorm_eNorm μ hp0 hp hs' (by simp)
    _ = ((1 : ℝ≥0) * ‖f‖ₑ / s) ^ p.toReal := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg, Lp.eNorm_def, ENNReal.coe_one,
          one_mul, div_eq_mul_inv, mul_comm]

variable [NormedSpace ℝ F]

-- For `1 ≤ p < ∞`, the constant family `T n f = f` is linear almost everywhere and satisfies the
-- weak type bound with constant `1` and exponent `p`.
example (hp : p ≠ ∞) :
    IsAELinearFamily ℝ (fun (_ : ℕ) (f : Lp F p μ) ↦ (f : X → F)) μ ∧
      HasMaximalWeakTypeBound (fun (_ : ℕ) (f : Lp F p μ) ↦ (f : X → F)) 1 p.toReal μ :=
  ⟨.of_countable (fun _ ↦ Lp.coeFn_add) (fun _ ↦ Lp.coeFn_smul),
    hasMaximalWeakTypeBound_of_le hp fun _ _ _ ↦ le_rfl⟩

-- For `1 ≤ p < ∞`, truncation to an increasing sequence of sets that covers the space converges to
-- `f` almost everywhere, by the `L^p` statement with the whole space as the dense set.
example (hp : p ≠ ∞) {A : ℕ → Set X} (hA : Monotone A) (hU : ⋃ n, A n = univ) (f : Lp F p μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ (A n).indicator f x) atTop (𝓝 (f x)) := by
  have hlin : IsAELinearFamily ℝ (fun n (f : Lp F p μ) ↦ (A n).indicator f) μ := by
    refine .of_countable (fun n f g ↦ ?_) (fun n c f ↦ ?_)
    · filter_upwards [Lp.coeFn_add f g] with x hx
      rw [Pi.add_apply] at hx
      by_cases h : x ∈ A n
      · simpa [h] using hx
      · simp [h]
    · filter_upwards [Lp.coeFn_smul c f] with x hx
      rw [Pi.smul_apply] at hx
      by_cases h : x ∈ A n
      · simpa [h] using hx
      · simp [h]
  refine (hasMaximalWeakTypeBound_of_le hp fun n f x ↦ ?_).ae_tendsto_Lp_of_dense
    (ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp) hlin ?_ f
  · by_cases h : x ∈ A n <;> simp [h]
  · refine dense_univ.mono fun g _ ↦ ae_of_all _ fun x ↦ ?_
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hU ▸ mem_univ x)
    exact tendsto_const_nhds.congr' <| (eventually_ge_atTop n).mono fun m hm ↦
      (indicator_of_mem (hA hm hn) _).symm

-- The case `p = ∞`, assuming the weak type bound with an exponent `q > 0`, with convergence known
-- only on a dense set `D`.
example {T : ℕ → Lp F ∞ μ → X → F} {C : ℝ≥0} {q : ℝ} (hq : 0 < q)
    (h : HasMaximalWeakTypeBound T C q μ) (hT : IsAELinearFamily ℝ T μ)
    {D : Set (Lp F ∞ μ)} (hD : Dense D)
    (hconv : ∀ g ∈ D, ∀ᵐ x ∂μ, Tendsto (fun n ↦ T n g x) atTop (𝓝 (g x))) (f : Lp F ∞ μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ T n f x) atTop (𝓝 (f x)) :=
  h.ae_tendsto_Lp_of_dense hq hT (hD.mono hconv) f

end Dominated

/-! ### Linear maps into functions -/

section LinearMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F]

-- For a sequence of linear maps into functions with values in a complete space `F`, satisfying the
-- weak type bound with exponent `1`: convergence almost everywhere on a dense set of vectors gives
-- convergence almost everywhere for every vector.
example (T : ℕ → E →ₗ[ℝ] X → F) (C : ℝ≥0)
    (h : ∀ f, ∀ s : ℝ≥0, 0 < s →
      μ {x | (s : ℝ≥0∞) < ⨆ n, ‖T n f x‖ₑ} ≤ (C * ‖f‖ₑ / s) ^ (1 : ℝ))
    {D : Set E} (hD : Dense D)
    (hconv : ∀ g ∈ D, ∀ᵐ x ∂μ, ∃ y, Tendsto (fun n ↦ T n g x) atTop (𝓝 y)) (f : E) :
    ∀ᵐ x ∂μ, ∃ y, Tendsto (fun n ↦ T n f x) atTop (𝓝 y) :=
  HasMaximalWeakTypeBound.ae_exists_tendsto_of_dense h one_pos
    (IsAELinearFamily.of_linearMap T) (hD.mono hconv) f

-- For a sequence of linear maps into functions with values in a complete space `F`, satisfying the
-- weak type bound with an exponent `q > 0`, the submodule of almost everywhere convergence is
-- closed.
example (T : ℕ → E →ₗ[ℝ] X → F) {C : ℝ≥0} {q : ℝ} (hq : 0 < q)
    (h : HasMaximalWeakTypeBound (fun n ↦ ⇑(T n)) C q μ) :
    IsClosed ((IsAELinearFamily.of_linearMap (μ := μ) T).convergenceSubmodule atTop : Set E) :=
  h.isClosed_setOfPred_ae_exists_tendsto hq (.of_linearMap T) atTop

-- A bound of the maximal function by `C * ‖f‖` almost everywhere implies smallness in measure, so
-- the version with that hypothesis applies.
example (T : ℕ → E →ₗ[ℝ] X → F) (C : ℝ≥0)
    (h : ∀ f, ∀ᵐ x ∂μ, ⨆ n, ‖T n f x‖ₑ ≤ C * ‖f‖ₑ) :
    IsClosed {f | ∀ᵐ x ∂μ, ∃ y, Tendsto (fun n ↦ T n f x) atTop (𝓝 y)} := by
  refine IsMaximalSmallInMeasure.isClosed_setOfPred_ae_exists_tendsto (fun s hs ↦ ?_)
    (IsAELinearFamily.of_linearMap T) atTop
  have h1 : Tendsto (fun f : E ↦ C * ‖f‖ₑ) (𝓝 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul ((continuous_eNorm (E := E)).tendsto 0)
      (Or.inr (ENNReal.coe_ne_top (r := C)))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h1.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < s by exact_mod_cast hs))] with f hf
  refine (measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 (h f))).symm
  exact not_le.2 (hf.trans hx)

end LinearMap

#print axioms HasMaximalWeakTypeBound.isClosed_setOfPred_ae_exists_tendsto

#print axioms HasMaximalWeakTypeBound.ae_exists_tendsto_of_dense

#print axioms HasMaximalWeakTypeBound.ae_tendsto_Lp_of_dense

#print axioms IsMaximalSmallInMeasure.isClosed_setOfPred_ae_exists_tendsto

#print axioms IsMaximalSmallInMeasure.isClosed_setOfPred_ae_tendsto

end MathlibExtTest.MeasureTheory.Function.BanachPrinciple
