/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Chemistry.FiniteEnsembles
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-!
# Random energy model of heteropolymer folding

The model data of the Derrida–Bryngelson–Wolynes random energy model: the joint law of the
non-native energies, its expected spectrum and density of states, the leading-order
microcanonical entropy and its window, and the conditions that tie them together. The product
of the Gaussian energy laws satisfies these conditions, which constructs the model.
-/

@[expose] public section

namespace Domains.Biology.Biophysics.RandomEnergyModel

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- **Joint law of the non-native energies.** The law of `M` independent Gaussian energies of
mean `E₀` and variance `ΔE ^ 2`. -/
noncomputable def energyLaw (M : ℕ) (E₀ ΔE : ℝ) : Measure (Fin M → ℝ) :=
  Measure.pi (fun _ : Fin M => gaussianReal E₀ ⟨ΔE ^ 2, sq_nonneg ΔE⟩)

/-- **Expected spectrum of the energy levels.** On a measurable set, the expected number of
conformations whose energies lie in that set. -/
noncomputable def expectedSpectrum (M : ℕ) (μ : Measure (Fin M → ℝ)) : Measure ℝ :=
  ∑ i : Fin M, Measure.map (fun energies => energies i) μ

/-- **Expected density of states.** The sum of the `M` Gaussian marginal densities. -/
noncomputable def densityOfStates (M : ℕ) (E₀ ΔE E : ℝ) : ℝ :=
  (M : ℝ) * gaussianPDFReal E₀ ⟨ΔE ^ 2, sq_nonneg ΔE⟩ E

/-- **Leading-order microcanonical entropy.** In nats times `kB`, omitting the Gaussian
normalization term. Its nonnegative window is distinct from the Gaussian laws' support. -/
noncomputable def microcanonicalEntropy (N : ℕ) (γ E₀ ΔE kB E : ℝ) : ℝ :=
  kB * ((N : ℝ) * Real.log γ - (E - E₀) ^ 2 / (2 * ΔE ^ 2))

/-- **Lower edge of the entropy window.** The lower edge of the nonnegative leading-order
entropy window. -/
noncomputable def lowerSupportEdge (N : ℕ) (γ E₀ ΔE : ℝ) : ℝ :=
  E₀ - ΔE * Real.sqrt (2 * (N : ℝ) * Real.log γ)

/-- **Admissible energy law of the random energy model.** Conditions on the joint energy law,
expected spectrum, and leading-order entropy. -/
def admissibleEnergyLaw (N M : ℕ) (γ E₀ ΔE kB : ℝ)
    (μ : Measure (Fin M → ℝ)) : Prop :=
  μ = energyLaw M E₀ ΔE ∧
  1 < M ∧
  IsProbabilityMeasure μ ∧
  iIndepFun (fun i : Fin M => fun energies : Fin M → ℝ => energies i) μ ∧
  (∀ i : Fin M, HasLaw (fun energies : Fin M → ℝ => energies i)
    (gaussianReal E₀ ⟨ΔE ^ 2, sq_nonneg ΔE⟩) μ) ∧
  expectedSpectrum M μ =
    volume.withDensity (fun E => ENNReal.ofReal (densityOfStates M E₀ ΔE E)) ∧
  (∀ E : ℝ, densityOfStates M E₀ ΔE E =
    γ ^ N / (Real.sqrt (2 * Real.pi) * ΔE) *
      Real.exp (-(E - E₀) ^ 2 / (2 * ΔE ^ 2))) ∧
  (∀ E : ℝ, |E - E₀| ≤ ΔE * Real.sqrt (2 * (N : ℝ) * Real.log γ) →
    0 ≤ microcanonicalEntropy N γ E₀ ΔE kB E) ∧
  microcanonicalEntropy N γ E₀ ΔE kB (lowerSupportEdge N γ E₀ ΔE) = 0

end Domains.Biology.Biophysics.RandomEnergyModel

namespace WantedExt.Biology.RandomEnergyModelWanted

open MeasureTheory ProbabilityTheory
open Domains.Biology.Biophysics.RandomEnergyModel

/-- **Derrida–Bryngelson–Wolynes random energy model.** A heteropolymer of length `N ≥ 1`
has `M = γ ^ N > 1` non-native conformations, with independent Gaussian energies of mean `E₀`
and variance `ΔE ^ 2`. The model data is the joint energy law on `Fin M → ℝ`, together
with all defining conditions in `admissibleEnergyLaw`. Its expected counting measure has density
`γ ^ N / (sqrt (2 * π) * ΔE) * exp (-(E - E₀) ^ 2 / (2 * ΔE ^ 2))`.
The leading-order microcanonical entropy is
`kB * (N * log γ - (E - E₀) ^ 2 / (2 * ΔE ^ 2))`; it is nonnegative when
`|E - E₀| ≤ ΔE * sqrt (2 * N * log γ)` and vanishes at the lower edge
`E₀ - ΔE * sqrt (2 * N * log γ)`.

The finite-state interpretation requires the integrality condition `(M : ℝ) = γ ^ N`,
made explicit by `hM`; no rounding of `γ ^ N` is used. The product Borel probability space
supplies measurable energies. The entropy is the leading-order expression, with the Gaussian
normalization term omitted. Its nonnegative window is distinct from the Gaussian support,
which is the entire real line. The asymptotic typical-minimum interpretation is a separate remark.

Sources: B. Derrida, "Random-energy model: An exactly solvable model of disordered systems",
Physical Review B 24(5) (1981), 2613–2626, Section II,
https://doi.org/10.1103/PhysRevB.24.2613;
J. D. Bryngelson and P. G. Wolynes, "Spin glasses and the statistical mechanics of protein
folding", Proceedings of the National Academy of Sciences 84(21) (1987), 7524–7528,
"The Model", https://doi.org/10.1073/pnas.84.21.7524. -/
public noncomputable def randomEnergyModel (N M : ℕ) (γ E₀ ΔE kB : ℝ)
    (hN : 1 ≤ N) (hγ : 1 < γ) (hM : (M : ℝ) = γ ^ N)
    (hΔE : 0 < ΔE) (hkB : 0 < kB) :
    {μ : Measure (Fin M → ℝ) // admissibleEnergyLaw N M γ E₀ ΔE kB μ} := by
  refine ⟨energyLaw M E₀ ΔE, ?_⟩
  -- The product of `M` copies of a Gaussian law of variance `v` is a probability measure whose
  -- coordinates are independent, each with that law.
  have hpi : ∀ v : NNReal, IsProbabilityMeasure (Measure.pi fun _ : Fin M => gaussianReal E₀ v) ∧
      iIndepFun (fun i : Fin M => fun energies : Fin M → ℝ => energies i)
        (Measure.pi fun _ : Fin M => gaussianReal E₀ v) ∧
      ∀ i : Fin M, HasLaw (fun energies : Fin M → ℝ => energies i) (gaussianReal E₀ v)
        (Measure.pi fun _ : Fin M => gaussianReal E₀ v) := fun v =>
    ⟨inferInstance, iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id,
      fun i => ⟨(measurable_pi_apply i).aemeasurable,
        (measurePreserving_eval (fun _ : Fin M => gaussianReal E₀ v) i).map_eq⟩⟩
  -- For a nonzero variance, the coordinate laws add up to `M` times the Gaussian density.
  have hspec : ∀ v : NNReal, v ≠ 0 →
      ∑ i : Fin M, (Measure.pi fun _ : Fin M => gaussianReal E₀ v).map
          (fun energies : Fin M → ℝ => energies i) =
        volume.withDensity (fun E => ENNReal.ofReal ((M : ℝ) * gaussianPDFReal E₀ v E)) := by
    intro v hv
    have hmap : ∀ i : Fin M, (Measure.pi fun _ : Fin M => gaussianReal E₀ v).map
        (fun energies : Fin M → ℝ => energies i) = gaussianReal E₀ v := fun i =>
      ((hpi v).2.2 i).map_eq
    simp only [hmap, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ENNReal M, gaussianReal_of_var_ne_zero E₀ hv,
      ← withDensity_smul _ (measurable_gaussianPDF _ _)]
    congr 1
    funext E
    simp [gaussianPDF, ENNReal.ofReal_mul (Nat.cast_nonneg M)]
  have hv : (⟨ΔE ^ 2, sq_nonneg ΔE⟩ : NNReal) ≠ 0 := fun h =>
    (pow_pos hΔE 2).ne' (congrArg (fun x : NNReal => (x : ℝ)) h)
  obtain ⟨hprob, hindep, hlaw⟩ := hpi ⟨ΔE ^ 2, sq_nonneg ΔE⟩
  have hlog : 0 ≤ 2 * (N : ℝ) * Real.log γ := by
    have := Real.log_nonneg hγ.le
    positivity
  have hsq : (ΔE * Real.sqrt (2 * (N : ℝ) * Real.log γ)) ^ 2 =
      ΔE ^ 2 * (2 * (N : ℝ) * Real.log γ) := by
    rw [mul_pow, Real.sq_sqrt hlog]
  refine ⟨rfl, ?_, hprob, hindep, hlaw, hspec _ hv, ?_, ?_, ?_⟩
  · have hpow : (1 : ℝ) < γ ^ N := one_lt_pow₀ hγ (by omega)
    have h1 : (1 : ℝ) < M := by rw [hM]; exact hpow
    exact_mod_cast h1
  · intro E
    change (M : ℝ) * ((Real.sqrt (2 * Real.pi * ΔE ^ 2))⁻¹ *
      Real.exp (-(E - E₀) ^ 2 / (2 * ΔE ^ 2))) = _
    rw [hM, Real.sqrt_mul (by positivity) (ΔE ^ 2), Real.sqrt_sq hΔE.le]
    ring
  · intro E hE
    have h2 : (E - E₀) ^ 2 ≤ ΔE ^ 2 * (2 * (N : ℝ) * Real.log γ) := by
      rw [← hsq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hE 2
    rw [microcanonicalEntropy]
    refine mul_nonneg hkB.le (sub_nonneg.mpr ?_)
    rw [div_le_iff₀ (by positivity)]
    exact h2.trans_eq (by ring)
  · have hedge : (E₀ - ΔE * Real.sqrt (2 * (N : ℝ) * Real.log γ) - E₀) ^ 2 /
        (2 * ΔE ^ 2) = (N : ℝ) * Real.log γ := by
      rw [show E₀ - ΔE * Real.sqrt (2 * (N : ℝ) * Real.log γ) - E₀ =
          -(ΔE * Real.sqrt (2 * (N : ℝ) * Real.log γ)) by ring, neg_sq, hsq]
      field_simp
    rw [microcanonicalEntropy, lowerSupportEdge, hedge, sub_self, mul_zero]

end WantedExt.Biology.RandomEnergyModelWanted
