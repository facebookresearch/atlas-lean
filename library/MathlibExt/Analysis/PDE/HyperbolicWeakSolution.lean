/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.CylinderSobolev
public import MathlibExt.Analysis.PDE.NeumannCylinder
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Weak solutions of second-order hyperbolic equations

The spatial test space retains the value and all first derivatives as separate `L²` coordinates.
The finite product norm induces convergence in each coordinate, as in `MemH10On`.
Time comes first in the coefficient functions, so we swap the factors of the space-time cylinder.
-/

@[expose] public section

namespace MathlibExt.Analysis.PDE.HyperbolicWeakSolution

open MeasureTheory Filter
open scoped ContDiff
open EllipticRegularityWanted (IsTestFunctionOn MemH10On IsWeakPartialDerivOn IsWeakSolutionOn)
open CylinderSobolev (MemLqSobolev)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

noncomputable section

variable {n : ℕ} (U : Set (E n))

/-- Real `L²` on `U` with restricted Lebesgue measure. -/
abbrev H := Lp ℝ 2 (volume.restrict U)

/-- The ambient space of a value and `n` first derivatives, all in `L²(U)`. -/
abbrev J := H U × (Fin n → H U)

/-- Value and first derivative classes of smooth functions compactly supported in `U`. -/
def testJets : Set (J U) :=
  {w | ∃ φ, IsTestFunctionOn U φ ∧ φ =ᵐ[volume.restrict U] (w.1 : E n → ℝ) ∧
    ∀ i, partialDeriv i φ =ᵐ[volume.restrict U] (w.2 i : E n → ℝ)}

/-- The closed real span of the smooth test jets in the product norm. -/
def Vsub : Submodule ℝ (J U) := (Submodule.span ℝ (testJets U)).topologicalClosure

/-- Zero-boundary `H¹` realized as the closed subspace of test jets. -/
abbrev V := ↥(Vsub U)

/-- The continuous real dual of the zero-boundary test space. -/
abbrev D := V U →L[ℝ] ℝ

/-- The continuous linear projection to the value in `L²(U)`. -/
def inc : V U →L[ℝ] H U :=
  (ContinuousLinearMap.fst ℝ (H U) (Fin n → H U)).comp (Vsub U).subtypeL

/-- Pair `f` with the value of each test vector by the real `L²` inner product. -/
def lift (f : H U) : D U := (innerSL ℝ f).comp (inc U)

/-- The divergence-form bilinear integral with value and gradient representatives supplied
separately. The first index of `a` pairs with `Du`, as in `IsWeakSolutionOn`. -/
def balance (a : Fin n → Fin n → E n → ℝ) (b : Fin n → E n → ℝ) (c u : E n → ℝ)
    (Du : Fin n → E n → ℝ) (v : E n → ℝ) (Dv : Fin n → E n → ℝ) : ℝ :=
  ∫ x in U, (∑ i, ∑ j, a i j x * Du i x * Dv j x +
    ∑ i, b i x * Du i x * v x + c x * u x * v x)

open scoped Classical in
/-- Choose a test vector representing `φ` and its classical first derivatives almost everywhere
on `U`, or zero if there is no such vector. -/
def testVector (φ : E n → ℝ) : V U :=
  if h : ∃ w : V U, φ =ᵐ[volume.restrict U] (w.val.1 : E n → ℝ) ∧
      ∀ i, partialDeriv i φ =ᵐ[volume.restrict U] (w.val.2 i : E n → ℝ) then h.choose else 0

/-- For a smooth test function compactly supported in `U`, the chosen vector represents
both its value and every first derivative almost everywhere on `U`. -/
theorem testVector_spec {φ : E n → ℝ} (h : IsTestFunctionOn U φ) :
    φ =ᵐ[volume.restrict U] ((testVector U φ).val.1 : E n → ℝ) ∧
      ∀ i, partialDeriv i φ =ᵐ[volume.restrict U] ((testVector U φ).val.2 i : E n → ℝ) := by
  have hφ : MemLp φ 2 (volume.restrict U) :=
    h.1.continuous.memLp_of_hasCompactSupport h.2.1
  have hd (i : Fin n) : MemLp (partialDeriv i φ) 2 (volume.restrict U) := by
    have hc : Continuous (partialDeriv i φ) :=
      (h.1.continuous_fderiv (by simp)).clm_apply continuous_const
    exact hc.memLp_of_hasCompactSupport (h.2.1.fderiv_apply ℝ (EuclideanSpace.single i 1))
  let w : J U := (hφ.toLp φ, fun i => (hd i).toLp (partialDeriv i φ))
  have hw : w ∈ testJets U :=
    ⟨φ, h, hφ.coeFn_toLp.symm, fun i => (hd i).coeFn_toLp.symm⟩
  have hmem : w ∈ Vsub U := Submodule.le_topologicalClosure _ (Submodule.subset_span hw)
  have hex : ∃ v : V U, φ =ᵐ[volume.restrict U] (v.val.1 : E n → ℝ) ∧
      ∀ i, partialDeriv i φ =ᵐ[volume.restrict U] (v.val.2 i : E n → ℝ) :=
    ⟨⟨w, hmem⟩, hφ.coeFn_toLp.symm, fun i => (hd i).coeFn_toLp.symm⟩
  rw [testVector, dite_eq_left hex]
  exact hex.choose_spec

/-- The spatial equation at one time. The zero-boundary function `u` has one square-integrable
weak gradient for which the acceleration `L` plus the bilinear form equals the pairing with `f`
on every test vector and on the original representatives of every smooth test function. -/
def At (a : Fin n → Fin n → E n → ℝ) (b : Fin n → E n → ℝ) (c f u : E n → ℝ)
    (L : D U) : Prop :=
  MemH10On U u ∧ ∃ Du : Fin n → E n → ℝ,
    (∀ i, MemLp (Du i) 2 (volume.restrict U) ∧ IsWeakPartialDerivOn U i u (Du i)) ∧
    (∀ v : V U, L v + balance U a b c u Du (v.val.1 : E n → ℝ) (fun i => v.val.2 i) =
      ∫ x in U, f x * (v.val.1 : E n → ℝ) x) ∧
    ∀ φ, IsTestFunctionOn U φ →
      L (testVector U φ) + balance U a b c u Du φ (fun i => partialDeriv i φ) = ∫ x in U, f x * φ x

/-- At zero acceleration the spatial equation implies the elliptic weak equation on `U`. -/
theorem At.steady {a : Fin n → Fin n → E n → ℝ} {b : Fin n → E n → ℝ} {c f u : E n → ℝ}
    (h : At U a b c f u 0) : IsWeakSolutionOn U a b c f u := by
  obtain ⟨hu, Du, hDu, _, htest⟩ := h
  refine ⟨hu.1, Du, hDu, fun φ hφ => ?_⟩
  simpa only [zero_apply, zero_add, balance] using htest φ hφ

/-- The distributional time derivative identity for `x` and `y` in a real normed space,
tested against smooth scalar functions compactly supported in `(0,T)`. -/
def timeWeak {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] (T : ℝ) (x y : ℝ → B) : Prop :=
  ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Set.Ioo 0 T →
    ∫ t in Set.Ioo 0 T, deriv ψ t • x t = -∫ t in Set.Ioo 0 T, ψ t • y t

/-- All coefficients are `C¹` on `Z`, and the principal matrix is symmetric and uniformly
positive definite there with a single positive lower bound. -/
def Field (Z : Set (ℝ × E n)) (a : ℝ → Fin n → Fin n → E n → ℝ)
    (b : ℝ → Fin n → E n → ℝ) (c : ℝ → E n → ℝ) : Prop :=
  (∀ i j, ContDiffOn ℝ 1 (fun z : ℝ × E n => a z.1 i j z.2) Z) ∧
  (∀ i, ContDiffOn ℝ 1 (fun z : ℝ × E n => b z.1 i z.2) Z) ∧
  ContDiffOn ℝ 1 (Function.uncurry c) Z ∧
  (∀ z ∈ Z, ∀ i j, a z.1 i j z.2 = a z.1 j i z.2) ∧
  ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Z, ∀ ξ : Fin n → ℝ,
    δ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a z.1 i j z.2 * ξ i * ξ j

/-- The weak hyperbolic problem on bounded open `U` for `T > 0`, with `Field` on the closed
cylinder. The forcing `f`, displacement `u`, velocity `v`, and acceleration `L` are square
integrable in time with values in `H U`, `V U`, `H U`, and `D U`, respectively. The displacement
has a space-time `L²(0,T; H¹(U))` representative with zero boundary values almost everywhere
in time. The two weak time derivative identities hold in `H U` and `D U`, respectively.
Continuous representatives on `[0,T]` take the initial values `g : V U` in `H U` and `h : H U`
in `D U`. Almost every time slice satisfies `At`, testing against all of `V U`.

The returned predicate carries the consequence that almost every slice with zero acceleration
solves the divergence-form elliptic equation. -/
def problem (T : ℝ) (a : ℝ → Fin n → Fin n → E n → ℝ)
    (b : ℝ → Fin n → E n → ℝ) (c : ℝ → E n → ℝ) (f : ℝ → H U) (g : V U) (h : H U)
    (u : ℝ → V U) (v : ℝ → H U) (L : ℝ → D U) :
    {P : Prop // P → ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), L t = 0 →
      IsWeakSolutionOn U (a t) (b t) (c t) (f t) (inc U (u t))} := by
  let μ := (volume : Measure ℝ).restrict (Set.Ioo 0 T)
  let repr := fun t => (inc U (u t) : E n → ℝ)
  refine ⟨IsOpen U ∧ Bornology.IsBounded U ∧ 0 < T ∧
    Field (closure (Prod.swap ⁻¹' NeumannCylinder.cylinder U T)) a b c ∧
    MemLp f 2 μ ∧ MemLp u 2 μ ∧ MemLp v 2 μ ∧ MemLp L 2 μ ∧
    (∃ w : ℝ → E n → ℝ, MemLqSobolev 2 1 2 T U w ∧
      ∀ᵐ t ∂μ, MemH10On U (w t) ∧ w t =ᵐ[volume.restrict U] repr t) ∧
    timeWeak T (fun t => inc U (u t)) v ∧ timeWeak T (fun t => lift U (v t)) L ∧
    (∃ x : ℝ → H U, ContinuousOn x (Set.Icc 0 T) ∧ x =ᵐ[μ] (fun t => inc U (u t)) ∧
      x 0 = inc U g) ∧
    (∃ y : ℝ → D U, ContinuousOn y (Set.Icc 0 T) ∧ y =ᵐ[μ] (fun t => lift U (v t)) ∧
      y 0 = lift U h) ∧
    (∀ᵐ t ∂μ, At U (a t) (b t) (c t) (f t) (repr t) (L t)), ?_⟩
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hw⟩
  filter_upwards [hw] with t ht he
  rw [he] at ht
  exact At.steady U ht

end

end MathlibExt.Analysis.PDE.HyperbolicWeakSolution
