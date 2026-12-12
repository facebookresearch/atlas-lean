/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FieldSimp

/-!
# The Fourier Barron class and its spectral first-moment norm

A. R. Barron (*Universal approximation bounds for superpositions of a sigmoidal function*, IEEE
Trans. Inform. Theory 39 (1993), 930–945, §§II–III) approximates the functions on a ball
`B_r = {x : ‖x‖ ≤ r}` of `ℝ^d` that have a Fourier representation

`f x = f 0 + ∫ (exp (i ⟪ω, x⟫) - 1) dF̃ ω`

for a complex Borel measure `F̃`, at a rate set by the first frequency moment
`C(F̃) = ∫ ‖ω‖ d|F̃| ω`, and the functions whose best such moment is at most `C` form the Fourier
Barron class `Γ_C`.

A complex Borel measure of finite total variation is a complex density `F` against a σ-finite
positive measure `μ`, with `d|F̃| = ‖F‖ dμ`, and every such pair with `F` integrable is one; this
file takes the pair, since Mathlib carries the total variation of a signed measure but not of a
complex one. The first moment of a pair is then `∫⁻ ‖ω‖ ‖F ω‖ dμ`, which is `C(F̃)`, and nothing
below depends on the choice of `μ` within a pair: scaling `μ` and `F` inversely leaves both the
representation and its first moment alone.

* `IsFourierRepresentation`: the pair `(μ, F)` represents `f` on `B_r`.
* `firstMoment`: `∫⁻ ‖ω‖ ‖F ω‖ dμ`, Barron's `C(F̃)`, in `[0, ∞]`.
* `fourierBarronConstant`: the infimum of the first moments of the representations of `f` on
  `B_r`, and `∞` when `f` has none.
* `fourierBarronClass`: the functions whose constant is at most `C`.
* `fourierBarronConstant_le_lintegral`: a function given on `B_r` by the inverse Fourier integral
  of an integrable `g` has constant at most `∫⁻ ‖ω‖ ‖g ω‖`, the page's last clause.

Barron's approximation theorem for superpositions of a sigmoid, the rate these quantities serve,
is not formalized here.

## References

* A. R. Barron, *Universal approximation bounds for superpositions of a sigmoidal function*, IEEE
  Transactions on Information Theory 39 (1993), no. 3, 930–945,
  <https://doi.org/10.1109/18.256500>, Sections II and III.
-/

@[expose] public section

set_option autoImplicit false

namespace CSLibExt.MachineLearning.NeuralNetworks.FourierBarron

open MeasureTheory Complex
open scoped ENNReal RealInnerProductSpace

variable {d : ℕ}

/-- **The character of the Fourier representation**, `ω ↦ exp (i ⟪ω, x⟫) - 1`: the factor of the
integrand that does not depend on the measure. -/
noncomputable def character (x ω : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (Complex.I * (⟪ω, x⟫ : ℝ)) - 1

/-- The character vanishes at the origin, where the representation reads `f 0 = f 0`. -/
@[simp]
theorem character_zero (ω : EuclideanSpace ℝ (Fin d)) : character 0 ω = 0 := by
  simp [character]

/-- The character is bounded by `2`. -/
theorem norm_character_le (x ω : EuclideanSpace ℝ (Fin d)) : ‖character x ω‖ ≤ 2 := by
  have h : ‖Complex.exp (Complex.I * (⟪ω, x⟫ : ℝ))‖ = 1 := by
    rw [mul_comm]
    simp [Complex.norm_exp_ofReal_mul_I]
  calc ‖character x ω‖ ≤ ‖Complex.exp (Complex.I * (⟪ω, x⟫ : ℝ))‖ + ‖(1 : ℂ)‖ :=
        norm_sub_le _ _
    _ = 2 := by rw [h]; norm_num

/-- **A Fourier representation of `f` on the ball of radius `r`**: a σ-finite measure `μ` on
frequencies and an integrable complex density `F`, standing together for the complex measure
`F̃` with `dF̃ = F dμ`, such that at every `x` of norm at most `r` the integrand is integrable and

`f x = f 0 + ∫ (exp (i ⟪ω, x⟫) - 1) F ω dμ ω`. -/
structure IsFourierRepresentation (r : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (F : EuclideanSpace ℝ (Fin d) → ℂ) : Prop where
  /-- The measure the density sits against is σ-finite. -/
  sigmaFinite : SigmaFinite μ
  /-- The complex measure has finite total variation. -/
  mass : Integrable F μ
  /-- The integrand is integrable at every point of the ball. -/
  integrable : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ r →
    Integrable (fun ω => character x ω * F ω) μ
  /-- The representation holds at every point of the ball. -/
  eq : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ r →
    (f x : ℂ) = (f 0 : ℂ) + ∫ ω, character x ω * F ω ∂μ

/-- **The spectral first moment** `∫⁻ ‖ω‖ ‖F ω‖ dμ` of a representation, Barron's `C(F̃)`, in
`[0, ∞]`. -/
noncomputable def firstMoment (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → ℂ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (‖ω‖ * ‖F ω‖) ∂μ

/-- **The Fourier Barron constant** of `f` on the ball of radius `r`: the infimum of the spectral
first moments of its Fourier representations there, and `∞` when `f` has none. -/
noncomputable def fourierBarronConstant (r : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ⨅ (μ : Measure (EuclideanSpace ℝ (Fin d))) (F : EuclideanSpace ℝ (Fin d) → ℂ)
    (_ : IsFourierRepresentation r f μ F), firstMoment μ F

/-- **The Fourier Barron class** `Γ_{C, B_r}`: the functions on the ball of radius `r` whose
Fourier Barron constant is at most `C`. -/
def fourierBarronClass (C : ℝ≥0∞) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | fourierBarronConstant r f ≤ C}

/-- A representation bounds the Fourier Barron constant by its first moment. -/
theorem fourierBarronConstant_le {r : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {F : EuclideanSpace ℝ (Fin d) → ℂ}
    (h : IsFourierRepresentation r f μ F) : fourierBarronConstant r f ≤ firstMoment μ F :=
  le_trans (iInf_le _ μ) (le_trans (iInf_le _ F) (iInf_le _ h))

/-- A representation of first moment at most `C` puts `f` in the class `Γ_C`. -/
theorem mem_fourierBarronClass {C : ℝ≥0∞} {r : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {F : EuclideanSpace ℝ (Fin d) → ℂ}
    (h : IsFourierRepresentation r f μ F) (hC : firstMoment μ F ≤ C) :
    f ∈ fourierBarronClass C r :=
  le_trans (fourierBarronConstant_le h) hC

/-- The Fourier Barron classes grow with the bound. -/
theorem fourierBarronClass_mono {C C' : ℝ≥0∞} (h : C ≤ C') (r : ℝ) :
    (fourierBarronClass C r : Set (EuclideanSpace ℝ (Fin d) → ℝ)) ⊆ fourierBarronClass C' r :=
  fun _ hf => le_trans hf h

/-- The zero density represents a constant function. -/
theorem isFourierRepresentation_const (r c : ℝ) :
    IsFourierRepresentation r (fun _ : EuclideanSpace ℝ (Fin d) => c) volume (fun _ => 0) where
  sigmaFinite := by infer_instance
  mass := integrable_zero _ _ _
  integrable := fun _ _ => by simp
  eq := fun _ _ => by simp

/-- **A constant function has Fourier Barron constant `0`.** -/
theorem fourierBarronConstant_const (r c : ℝ) :
    fourierBarronConstant r (fun _ : EuclideanSpace ℝ (Fin d) => c) = 0 := by
  refine le_antisymm ?_ bot_le
  have h := fourierBarronConstant_le (isFourierRepresentation_const (d := d) r c)
  simpa [firstMoment] using h

/-- **A constant function lies in every Fourier Barron class.** -/
theorem const_mem_fourierBarronClass (C : ℝ≥0∞) (r c : ℝ) :
    (fun _ : EuclideanSpace ℝ (Fin d) => c) ∈ fourierBarronClass C r := by
  simp [fourierBarronClass, fourierBarronConstant_const]

/-- **An inverse Fourier integral is a Fourier representation.** If `g` is integrable and `f`
agrees on the ball of radius `r` with `x ↦ ∫ exp (i ⟪ω, x⟫) g ω dω`, then `(volume, g)` represents
`f` there. -/
theorem isFourierRepresentation_of_inverse_fourier {r : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg : Integrable g volume)
    (hf : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ r →
      (f x : ℂ) = ∫ ω, Complex.exp (Complex.I * (⟪ω, x⟫ : ℝ)) * g ω)
    (hr : 0 ≤ r) : IsFourierRepresentation r f volume g where
  sigmaFinite := by infer_instance
  mass := hg
  integrable := fun x _ =>
    hg.bdd_mul (c := 2)
      ((Complex.measurable_exp.comp (by fun_prop)).aestronglyMeasurable.sub
        aestronglyMeasurable_const)
      (Filter.Eventually.of_forall fun ω => norm_character_le x ω)
  eq := fun x hx => by
    have h0 : (f 0 : ℂ) = ∫ ω, g ω := by
      have := hf 0 (by simpa using hr)
      simpa using this
    have hsplit : ∫ ω, character x ω * g ω
        = (∫ ω, Complex.exp (Complex.I * (⟪ω, x⟫ : ℝ)) * g ω) - ∫ ω, g ω := by
      have hmul : Integrable (fun ω => Complex.exp (Complex.I * (⟪ω, x⟫ : ℝ)) * g ω) volume := by
        refine hg.bdd_mul (c := 1)
          ((Complex.measurable_exp.comp (by fun_prop)).aestronglyMeasurable) ?_
        refine Filter.Eventually.of_forall fun ω => ?_
        rw [mul_comm]
        simp [Complex.norm_exp_ofReal_mul_I]
      calc ∫ ω, character x ω * g ω
          = ∫ ω, (Complex.exp (Complex.I * (⟪ω, x⟫ : ℝ)) * g ω - g ω) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
            simp [character, sub_mul]
        _ = _ := integral_sub hmul hg
    rw [hsplit, ← hf x hx, h0]
    ring

/-- **The spectral bound of the page's last clause.** If `g` is integrable and `f` agrees on the
ball of radius `r` with the inverse Fourier integral of `g`, then

`C_{f, B_r} ≤ ∫⁻ ‖ω‖ ‖g ω‖ dω`. -/
theorem fourierBarronConstant_le_lintegral {r : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg : Integrable g volume)
    (hf : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ r →
      (f x : ℂ) = ∫ ω, Complex.exp (Complex.I * (⟪ω, x⟫ : ℝ)) * g ω)
    (hr : 0 ≤ r) :
    fourierBarronConstant r f ≤ ∫⁻ ω, ENNReal.ofReal (‖ω‖ * ‖g ω‖) :=
  fourierBarronConstant_le (isFourierRepresentation_of_inverse_fourier hg hf hr)

end CSLibExt.MachineLearning.NeuralNetworks.FourierBarron
