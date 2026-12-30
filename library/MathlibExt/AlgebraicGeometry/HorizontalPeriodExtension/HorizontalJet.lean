/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Curvature of a horizontal grading

In flat coordinates, suppose a grading `W` has Wirtinger derivatives `T` and `R` of
degrees `-1` and `1` and all three maps are real C² locally. Differentiating the degree
equations and commuting mixed partials gives `∂̄T = [T,R]`. At the evaluation point
assume a matrix representation with `W` Hermitian, `R = -T†` and `∂̄R = -(∂T)†`. The
commutator term in the mixed derivative of `-tr(RT)` is then the squared
Hilbert–Schmidt norm of `[T,T†]`.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

section Calculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {z : ℂ} {f g : ℂ → E}

/-- Half the sum of the real partial derivative and `a` times the imaginary partial
derivative. The parameters `-I` and `I` give the two Wirtinger derivatives. -/
def wirtinger (a : ℂ) (f : ℂ → E) (z : ℂ) : E :=
  (2 : ℂ)⁻¹ • (fderiv ℝ f z 1 + a • fderiv ℝ f z Complex.I)

/-- Locally equal maps have equal Wirtinger derivatives at the center, by
`Filter.EventuallyEq.fderiv_eq`. -/
theorem wirtinger_congr (a : ℂ) (h : Filter.EventuallyEq (nhds z) f g) :
    wirtinger a f z = wirtinger a g z := by
  unfold wirtinger
  rw [h.fderiv_eq]

/-- Differentiation of a difference of real differentiable maps, from `fderiv_fun_sub`. -/
theorem wirtinger_sub (a : ℂ) (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtinger a (fun w => f w - g w) z = wirtinger a f z - wirtinger a g z := by
  simp only [wirtinger, fderiv_fun_sub hf hg, sub_apply, smul_sub, smul_add]
  abel

/-- The Wirtinger derivative commutes with the differential of a complex
differentiable outer function when the inner function is real differentiable. -/
theorem wirtinger_comp {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {f : ℂ → F} {g : F → G}
    {L : F →L[ℂ] G} (a : ℂ) (hg : HasFDerivAt g L (f z)) (hf : DifferentiableAt ℝ f z) :
    wirtinger a (fun t => g (f t)) z = L (wirtinger a f z) := by
  have h := ((hg.restrictScalars ℝ).comp z hf.hasFDerivAt).fderiv
  change fderiv ℝ (fun t => g (f t)) z = _ at h
  simp only [wirtinger, h, ContinuousLinearMap.comp_apply, map_smul, map_add]
  rfl

/-- A continuous complex-linear map commutes with the Wirtinger derivatives of a real
differentiable map by `wirtinger_comp`. -/
theorem wirtinger_linear (a : ℂ) (L : E →L[ℂ] F) (hf : DifferentiableAt ℝ f z) :
    wirtinger a (fun w => L (f w)) z = L (wirtinger a f z) := by
  exact wirtinger_comp a L.hasFDerivAt hf

/-- The product rule for real differentiable maps to a possibly noncommutative normed
algebra, from `fderiv_fun_mul'`. -/
theorem wirtinger_mul {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (a : ℂ) {u v : ℂ → A} (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    wirtinger a (fun w => u w * v w) z =
      wirtinger a u z * v z + u z * wirtinger a v z := by
  simp only [wirtinger, fderiv_fun_mul' hu hv, add_apply,
    smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    smul_mul_assoc, mul_smul_comm, add_mul, mul_add, smul_add]
  abel

/-- A Wirtinger derivative of a real C² map is real differentiable at the same point. -/
theorem wirtinger_differentiableAt (a : ℂ) (hf : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ (wirtinger a f) z := by
  have h := (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  exact ((h.clm_apply (differentiableAt_const 1)).add
    ((h.clm_apply (differentiableAt_const Complex.I)).const_smul a)).const_smul (2 : ℂ)⁻¹

/-- At a real C² point, apply the derivative of the Wirtinger derivative to a
direction by evaluating the second Fréchet derivative on the coordinate vectors. -/
theorem wirtinger_fderiv (a : ℂ) (hf : ContDiffAt ℝ 2 f z) (v : ℂ) :
    fderiv ℝ (wirtinger a f) z v = (2 : ℂ)⁻¹ •
      (fderiv ℝ (fderiv ℝ f) z v 1 + a • fderiv ℝ (fderiv ℝ f) z v Complex.I) := by
  have h := (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have d (w : ℂ) := h.clm_apply (differentiableAt_const (c := w))
  unfold wirtinger
  have h' : DifferentiableAt ℝ (fun w => a • fderiv ℝ f w Complex.I) z :=
    (d Complex.I).const_smul _
  have ht : DifferentiableAt ℝ (fun w => fderiv ℝ f w 1 + a • fderiv ℝ f w Complex.I) z :=
    (d 1).add h'
  rw [fderiv_fun_const_smul ht, fderiv_fun_add (d 1) h', fderiv_fun_const_smul (d Complex.I)]
  simp [fderiv_clm_apply h (differentiableAt_const _)]

/-- Two such derivatives commute at every real C² point by
`ContDiffAt.isSymmSndFDerivAt`. -/
theorem wirtinger_comm (a b : ℂ) (hf : ContDiffAt ℝ 2 f z) :
    wirtinger a (wirtinger b f) z = wirtinger b (wirtinger a f) z := by
  have h := hf.isSymmSndFDerivAt (by simp)
  conv_lhs => rw [wirtinger]
  conv_rhs => rw [wirtinger]
  simp only [wirtinger_fderiv _ hf, h.eq 1 Complex.I]
  module

end Calculus

local notation "dz" => wirtinger (-Complex.I)
local notation "db" => wirtinger Complex.I
section Horizontal

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- Pointwise conditions on a grading in flat coordinates. All three maps are real C².
The holomorphic and antiholomorphic derivatives of the grading have degrees `-1` and
`1`, respectively. -/
structure HorizontalAt (W T R : ℂ → A) (z : ℂ) : Prop where
  grading : ContDiffAt ℝ 2 W z
  lower : ContDiffAt ℝ 2 T z
  raise : ContDiffAt ℝ 2 R z
  dz_eq : dz W z = T z
  db_eq : db W z = R z
  down : T z * W z - W z * T z = T z
  up : W z * R z - R z * W z = R z

variable {W T R : ℂ → A} {z : ℂ}

private theorem wirtinger_bracket (a : ℂ) {f g : ℂ → A}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtinger a (fun w => f w * g w - g w * f w) z =
      wirtinger a f z * g z + f z * wirtinger a g z -
        (wirtinger a g z * f z + g z * wirtinger a f z) := by
  have d {u v : ℂ → A} (du : DifferentiableAt ℝ u z) (dv : DifferentiableAt ℝ v z) :
      DifferentiableAt ℝ (fun w => u w * v w) z := du.mul dv
  rw [wirtinger_sub a (d hf hg) (d hg hf), wirtinger_mul a hf hg, wirtinger_mul a hg hf]

/-- For a grading horizontal throughout a neighborhood, the mixed derivative is the
commutator of the lowering and raising derivatives, and commutes with the grading. -/
theorem horizontal_flat (h : ∀ᶠ w in nhds z, HorizontalAt W T R w) :
    db T z = T z * R z - R z * T z ∧ dz R z = db T z ∧ db T z * W z = W z * db T z := by
  have h₀ := h.self_of_nhds
  have dW := h₀.grading.differentiableAt (by decide)
  have dT := h₀.lower.differentiableAt (by decide)
  have dR := h₀.raise.differentiableAt (by decide)
  have hd : dz R z = db T z := by
    rw [← wirtinger_congr (-Complex.I) (f := db W) (g := R) (h.mono fun _ hw => hw.db_eq),
      ← wirtinger_congr Complex.I (f := dz W) (g := T) (h.mono fun _ hw => hw.dz_eq),
      wirtinger_comm _ _ h₀.grading]
  have l := wirtinger_congr Complex.I (f := fun w => T w * W w - W w * T w)
    (g := T) (z := z) (h.mono fun _ hw => hw.down)
  have r := wirtinger_congr (-Complex.I) (f := fun w => W w * R w - R w * W w)
    (g := R) (z := z) (h.mono fun _ hw => hw.up)
  rw [wirtinger_bracket _ dT dW, h₀.db_eq] at l
  rw [wirtinger_bracket _ dW dR, h₀.dz_eq, hd] at r
  have comm : db T z * W z = W z * db T z := by
    apply (smul_right_injective A (by norm_num : (2 : ℂ) ≠ 0))
    simp only [two_smul]
    rw [← sub_eq_zero]
    calc
      _ = (db T z * W z + T z * R z - (R z * T z + W z * db T z)) -
          (T z * R z + W z * db T z - (db T z * W z + R z * T z)) := by abel
      _ = 0 := by rw [l, r, sub_self]
  refine ⟨?_, hd, comm⟩
  rw [comm] at l
  exact l.symm.trans (by abel)

/-- If the grading is horizontal in a neighborhood, the holomorphic derivative of its
lowering component again has degree `-1`. -/
theorem horizontal_lower (h : ∀ᶠ w in nhds z, HorizontalAt W T R w) :
    dz T z * W z - W z * dz T z = dz T z := by
  have h₀ := h.self_of_nhds
  have l := wirtinger_congr (-Complex.I) (f := fun w => T w * W w - W w * T w)
    (g := T) (z := z) (h.mono fun _ hw => hw.down)
  rw [wirtinger_bracket _ (h₀.lower.differentiableAt (by decide))
    (h₀.grading.differentiableAt (by decide)), h₀.dz_eq] at l
  exact Eq.trans (by abel) l

private theorem horizontal_second (h : ∀ᶠ w in nhds z, HorizontalAt W T R w) :
    db (dz T) z = dz T z * R z - R z * dz T z + (T z * db T z - db T z * T z) := by
  have h₀ := h.self_of_nhds
  have ht : Filter.EventuallyEq (nhds z) (db T) (fun w => T w * R w - R w * T w) :=
    (eventually_eventually_nhds.mpr h).mono fun _ hw => (horizontal_flat hw).1
  rw [wirtinger_comm _ _ h₀.lower, wirtinger_congr _ ht,
    wirtinger_bracket _ (h₀.lower.differentiableAt (by decide))
      (h₀.raise.differentiableAt (by decide)), (horizontal_flat h).2.1]
  abel

variable {τ : A →L[ℂ] ℂ}

/-- The scalar density in flat coordinates, for the indicated continuous linear functional
and the two derivatives of the grading. -/
def horizontalEnergy (τ : A →L[ℂ] ℂ) (T R : ℂ → A) (w : ℂ) : ℂ := -τ (R w * T w)

private theorem energy_deriv (a : ℂ) {f g : ℂ → A}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtinger a (horizontalEnergy τ g f) z =
      -τ (wirtinger a f z * g z + f z * wirtinger a g z) := by
  have d : DifferentiableAt ℝ (fun w => f w * g w) z := hf.mul hg
  change wirtinger a (fun w => (-τ) (f w * g w)) z = _
  rw [wirtinger_linear _ _ d, wirtinger_mul _ hf hg]
  rfl

private theorem trace_bracket (cyc : ∀ x y, τ (x * y) = τ (y * x)) (x y v : A) :
    τ (x * (y * v - v * y)) = τ ((x * y - y * x) * v) := by
  rw [mul_sub, sub_mul, map_sub, map_sub, ← mul_assoc, ← mul_assoc x v, cyc (x * v) y,
    mul_assoc y]

/-- The first trace identity for a locally horizontal grading and a cyclic functional. -/
theorem horizontal_first (cyc : ∀ x y, τ (x * y) = τ (y * x))
    (h : ∀ᶠ w in nhds z, HorizontalAt W T R w) :
    dz (horizontalEnergy τ T R) z = -τ (R z * dz T z) := by
  obtain ⟨-, hd, hc⟩ := horizontal_flat h
  have ht := trace_bracket cyc (db T z) (W z) (T z)
  rw [hc, sub_self, zero_mul, map_zero, ← neg_sub, h.self_of_nhds.down, mul_neg,
    map_neg, neg_eq_zero] at ht
  rw [energy_deriv _ (h.self_of_nhds.raise.differentiableAt (by decide))
    (h.self_of_nhds.lower.differentiableAt (by decide)), map_add, hd, ht, zero_add]

/-- The mixed trace identity for a locally horizontal grading and a cyclic functional.
The square of the mixed derivative enters with a positive sign. -/
theorem horizontal_mixed (cyc : ∀ x y, τ (x * y) = τ (y * x))
    (h : ∀ᶠ w in nhds z, HorizontalAt W T R w) :
    db (dz (horizontalEnergy τ T R)) z =
      -τ (db R z * dz T z) + τ (db T z * db T z) := by
  have hh : Filter.EventuallyEq (nhds z) (dz (horizontalEnergy τ T R))
      (horizontalEnergy τ (dz T) R) :=
    (eventually_eventually_nhds.mpr h).mono fun _ hw => horizontal_first cyc hw
  have ht := trace_bracket cyc (R z) (T z) (db T z)
  rw [← neg_sub (T z * R z) (R z * T z), ← (horizontal_flat h).1, neg_mul, map_neg] at ht
  have hz : τ (R z * (dz T z * R z - R z * dz T z)) = 0 := by
    rw [← neg_sub, mul_neg, map_neg, trace_bracket cyc, sub_self, zero_mul, map_zero, neg_zero]
  rw [wirtinger_congr _ hh, energy_deriv _ (h.self_of_nhds.raise.differentiableAt (by decide))
    (wirtinger_differentiableAt _ h.self_of_nhds.lower), horizontal_second h, mul_add, map_add,
    map_add, hz, ht]
  abel

/-- The trace of the grading times the mixed derivative recovers the energy for a locally
horizontal grading and a cyclic functional. -/
theorem horizontal_grading_trace (cyc : ∀ x y, τ (x * y) = τ (y * x))
    (h : ∀ᶠ w in nhds z, HorizontalAt W T R w) :
    τ (W z * db T z) = horizontalEnergy τ T R z := by
  rw [(horizontal_flat h).1, trace_bracket cyc, ← neg_sub, h.self_of_nhds.down, neg_mul,
    map_neg, cyc]
  rfl

end Horizontal
section Trace

variable {ι : Type*} [Fintype ι]
local notation "Mat" => Matrix ι ι ℂ

private theorem trace_pair (X Y : Mat) :
    (star X * Y).trace = ∑ i : ι × ι, star (X i.2 i.1) * Y i.2 i.1 := by
  simp only [Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.star_apply]

/-- The trace of the Hermitian square is the sum of squared entry norms by the trace
expansion and `Complex.conj_mul'`. -/
theorem trace_square (X : Mat) :
    (star X * X).trace = ((∑ i : ι × ι, ‖X i.2 i.1‖ ^ 2 : ℝ) : ℂ) := by
  simp only [trace_pair, Complex.star_def, Complex.conj_mul', Complex.ofReal_sum,
    Complex.ofReal_pow]

/-- Cauchy–Schwarz for the trace pairing of complex square matrices, by
`Finset.sum_mul_sq_le_sq_mul_sq` on their entries. -/
theorem trace_cauchy (X Y : Mat) :
    ‖(star X * Y).trace‖ ^ 2 ≤ (star X * X).trace.re * (star Y * Y).trace.re := by
  rw [trace_square, trace_square, Complex.ofReal_re, Complex.ofReal_re, trace_pair]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul, norm_star]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ (fun i : ι × ι => ‖X i.2 i.1‖)
    (fun i : ι × ι => ‖Y i.2 i.1‖)

end Trace
section Curvature

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {W T R : ℂ → A} {z : ℂ}
  {τ : A →L[ℂ] ℂ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Curvature inequality in flat coordinates, with denominators cleared. Assume a horizontal
grading near `z` and a matrix representation preserving the trace functional. In this
representation at `z` the grading is Hermitian and the raising derivative and its
antiholomorphic derivative are the negatives of the adjoints of the lowering derivative
and its holomorphic derivative. Then the energy is real and nonnegative, and its mixed
derivative satisfies the stated cubic bound, including at zeros of the energy. -/
theorem horizontal_curvature (h : ∀ᶠ w in nhds z, HorizontalAt W T R w)
    (φ : A →ₐ[ℂ] Matrix ι ι ℂ) (hτ : ∀ x, τ x = (φ x).trace)
    (hw : star (φ (W z)) = φ (W z)) (hr : φ (R z) = -star (φ (T z)))
    (hy : φ (db R z) = -star (φ (dz T z))) :
    let u := horizontalEnergy τ T R
    (u z).im = 0 ∧ 0 ≤ (u z).re ∧
      (u z).re ^ 3 ≤ (1 + (τ (W z * W z)).re) *
        ((u z).re * (db (dz u) z).re - ‖dz u z‖ ^ 2) := by
  let u := horizontalEnergy τ T R
  have cyc (x y : A) : τ (x * y) = τ (y * x) := by
    rw [hτ, hτ, map_mul, map_mul, Matrix.trace_mul_comm]
  have hu : u z = (star (φ (T z)) * φ (T z)).trace := by
    unfold u horizontalEnergy
    rw [hτ, map_mul, hr, neg_mul, Matrix.trace_neg, neg_neg]
  have hpos : 0 ≤ (u z).re := by
    rw [hu, trace_square, Complex.ofReal_re]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  refine ⟨by change (u z).im = 0; rw [hu, trace_square, Complex.ofReal_im], hpos, ?_⟩
  have hd : star (φ (db T z)) = φ (db T z) := by
    rw [(horizontal_flat h).1, map_sub, map_mul, map_mul, hr]
    simp only [star_sub, star_mul, star_neg, star_star, neg_mul, mul_neg]
  let g := (τ (db T z * db T z)).re
  let f := (star (φ (dz T z)) * φ (dz T z)).trace.re
  have hg : 0 ≤ g := by
    unfold g
    rw [hτ, map_mul, ← show star (φ (db T z)) * φ (db T z) = φ (db T z) * φ (db T z)
      by rw [hd], trace_square, Complex.ofReal_re]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h₁ : ‖dz u z‖ ^ 2 ≤ (u z).re * f := by
    have eq : dz u z = (star (φ (T z)) * φ (dz T z)).trace := by
      rw [horizontal_first cyc h, hτ, map_mul, hr, neg_mul, Matrix.trace_neg, neg_neg]
    rw [eq, hu]
    exact trace_cauchy _ _
  have h₂ : (db (dz u) z).re = f + g := by
    rw [horizontal_mixed cyc h, hτ (db R z * dz T z), map_mul, hy, neg_mul,
      Matrix.trace_neg, neg_neg, Complex.add_re]
  let C := 1 + (τ (W z * W z)).re
  have hC : 0 ≤ C := by
    unfold C
    rw [hτ, map_mul, ← show star (φ (W z)) * φ (W z) = φ (W z) * φ (W z) by rw [hw],
      trace_square, Complex.ofReal_re]
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hu₂ : (u z).re ^ 2 ≤ C * g := by
    have q := trace_cauchy (φ (W z)) (φ (db T z))
    rw [hw, hd, ← map_mul, ← map_mul, ← map_mul, ← hτ, ← hτ, ← hτ,
      horizontal_grading_trace cyc h] at q
    have le : (u z).re ^ 2 ≤ ‖u z‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    exact (le.trans q).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) hg)
  change (u z).re ^ 3 ≤ C * ((u z).re * (db (dz u) z).re - ‖dz u z‖ ^ 2)
  rw [h₂]
  calc
    _ = (u z).re ^ 2 * (u z).re := pow_succ _ 2
    _ ≤ C * g * (u z).re := mul_le_mul_of_nonneg_right hu₂ hpos
    _ = C * ((u z).re * (f + g) - (u z).re * f) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left h₁ _) hC

end Curvature

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
