/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import MathlibExt.Analysis.Complex.ComplexHessian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Truncation to adjacent edges of a Newton diagram

Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AIM-SEVERAL_COMPLEX_VARIABLES-0029`, UM-20002871), CC BY 4.0 (not read; unverified).
Original source: AIM workshop *Emerging applications of complexity for CR mappings*,
[Plurisubharmonic polynomials](https://aimath.org/WWN/crmappings/crmappings.pdf),
Problem 2 (B. Stensønes), remark (not read; unverified).

The assertion here concerns plurisubharmonicity near zero, not decomposition as a sum of
weighted homogeneous polynomials. The proof uses an independently chosen example.
-/

@[expose] public section

namespace MathlibExt.Analysis.NeighboringNewtonEdgesAIMSeveralComplexVariablesProblem29Wanted

open MvPolynomial MetaMathlibExt
open scoped ComplexOrder

/-- The value `P(z, z̄, w, w̄)` at `x = (z, w) ∈ ℂ²` of a polynomial `P` in four variables, read
as `z, z̄, w, w̄` (indices `0, 1, 2, 3`). -/
noncomputable def evalZW (P : MvPolynomial (Fin 4) ℂ) (x : EuclideanSpace ℂ (Fin 2)) : ℂ :=
  eval ![x 0, starRingEnd ℂ (x 0), x 1, starRingEnd ℂ (x 1)] P

/-- `P(z, z̄, w, w̄)` is real for every `(z, w) ∈ ℂ²`. -/
def IsRealValued (P : MvPolynomial (Fin 4) ℂ) : Prop :=
  ∀ x : EuclideanSpace ℂ (Fin 2), (evalZW P x).im = 0

/-- A real-valued polynomial `p = ∑ p_{αβγδ} z^α z̄^β w^γ w̄^δ` is plurisubharmonic on `ℂ²`: its
complex Hessian `(∂²p/∂z_j∂z̄_k)` is positive semidefinite at every point. -/
def IsPlurisubharmonic (P : MvPolynomial (Fin 4) ℂ) : Prop :=
  IsRealValued P ∧ ∀ x, (complexHessian (fun y => (evalZW P y).re) x).PosSemidef

/-- For a polynomial `p = ∑ p_{αβγδ} z^α z̄^β w^γ w̄^δ` in `z, z̄, w, w̄` with complex coefficients,
its Newton diagram is `N(p) = {(α + β, γ + δ) ∈ ℕ² : p_{αβγδ} ≠ 0}`. -/
def newtonDiagram (P : MvPolynomial (Fin 4) ℂ) : Set (ℕ × ℕ) :=
  {ab | ∃ m ∈ P.support, (m 0 + m 1, m 2 + m 3) = ab}

/-- An extreme edge of the Newton diagram $N(p)$ is a subset with at least two distinct
points on a line $b = sa + c$ of slope $s < 0$. Every point of $N(p)$ outside that subset
must lie strictly above the line.

Source: [L. Simon and B. Stensønes, *On Newton diagrams of plurisubharmonic polynomials*
(Definition 3.1)][simon2018newton] (not read; unverified). -/
def IsExtremeEdge (P : MvPolynomial (Fin 4) ℂ) (E : Set (ℕ × ℕ)) : Prop :=
  E ⊆ newtonDiagram P ∧ (∃ e ∈ E, ∃ e' ∈ E, e ≠ e') ∧
    ∃ s c : ℝ, s < 0 ∧ (∀ e ∈ E, (e.2 : ℝ) = s * e.1 + c) ∧
      ∀ e ∈ newtonDiagram P, e ∉ E → s * e.1 + c < e.2

open Classical in
/-- The truncation `p_S = ∑_{(α + β, γ + δ) ∈ S} p_{αβγδ} z^α z̄^β w^γ w̄^δ`. -/
noncomputable def truncation (P : MvPolynomial (Fin 4) ℂ) (S : Set (ℕ × ℕ)) :
    MvPolynomial (Fin 4) ℂ :=
  ∑ m ∈ P.support with (m 0 + m 1, m 2 + m 3) ∈ S, monomial m (P.coeff m)

/-- The proposed claim is that for every real-valued plurisubharmonic polynomial $p$ on
$\mathbb{C}^2$ and distinct extreme edges $E_1,E_2$ of its Newton diagram with a common point,
the complex Hessian of the real part of the truncation to $E_1 \cup E_2$ is positive
semidefinite throughout some neighborhood of the origin.

Source: AIM workshop *Emerging applications of complexity for CR mappings*,
[Plurisubharmonic polynomials](https://aimath.org/WWN/crmappings/crmappings.pdf),
Problem 2 (B. Stensønes), remark (not read; unverified). Local form:
[L. Simon and B. Stensønes, *On Newton diagrams of plurisubharmonic polynomials*
(Question 3.6, first item)][simon2018newton] (not read; unverified). -/
def neighboringEdgesTruncationPsh : Prop :=
  ∀ (P : MvPolynomial (Fin 4) ℂ) (E₁ E₂ : Set (ℕ × ℕ)), IsPlurisubharmonic P →
    IsExtremeEdge P E₁ → IsExtremeEdge P E₂ → E₁ ≠ E₂ → (E₁ ∩ E₂).Nonempty →
      ∃ ε : ℝ, 0 < ε ∧ ∀ x : EuclideanSpace ℂ (Fin 2), ‖x‖ < ε →
        (complexHessian (fun y => (evalZW (truncation P (E₁ ∪ E₂)) y).re) x).PosSemidef

open scoped ComplexConjugate Topology

variable {n : ℕ}
local notation "E" => EuclideanSpace ℂ (Fin n)

private theorem realHessian_norm_sq_complex {f : E → ℂ} {x : E} (hf : ContDiffAt ℂ 2 f x)
    (a b : E) :
    realHessian (fun y => ‖f y‖ ^ 2) x a b =
      2 * (inner ℝ (f x) (fderiv ℂ (fderiv ℂ f) x a b) +
        inner ℝ (fderiv ℂ f x a) (fderiv ℂ f x b)) := by
  have h₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have h₂ := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsq := ((hf.restrict_scalars ℝ).norm_sq ℂ).fderiv_right (m := 1) (by norm_num)
  have happ := ((hsq.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const b x)).fderiv
  have hD : (fun y => fderiv ℝ (fun y => ‖f y‖ ^ 2) y b) =ᶠ[𝓝 x]
      (fun y => 2 * inner ℝ (f y) (fderiv ℂ f y b)) := by
    filter_upwards [h₁] with y hy
    rw [(hy.hasFDerivAt.restrictScalars ℝ).norm_sq.fderiv]
    simp [two_smul, two_mul]
  rw [hD.fderiv_eq] at happ
  have hinner := ((h₁.self_of_nhds.hasFDerivAt.restrictScalars ℝ).inner ℝ
    ((h₂.hasFDerivAt.clm_apply (hasFDerivAt_const b x)).restrictScalars ℝ)).const_mul 2
  rw [hinner.fderiv] at happ
  simpa [realHessian, fderivInnerCLM_apply] using (congrArg (fun L : E →L[ℝ] ℝ => L a) happ).symm

private theorem complexHessian_norm_sq {f : E → ℂ} {x : E} (hf : ContDiffAt ℂ 2 f x) :
    complexHessian (fun y => ‖f y‖ ^ 2) x =
      Matrix.vecMulVec (fun j => fderiv ℂ f x (EuclideanSpace.single j 1))
        (star (fun k => fderiv ℂ f x (EuclideanSpace.single k 1))) := by
  ext j k : 1
  apply Complex.ext <;>
    simp [complexHessian_apply, realHessian_norm_sq_complex hf, Complex.inner,
      Matrix.vecMulVec_apply, smul_eq_mul] <;> ring

private theorem complexHessian_add_sub {f g h : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x) :
    complexHessian (fun y => f y + g y - h y) x =
      complexHessian f x + complexHessian g x - complexHessian h x := by
  have e {u : E → ℝ} (hu : ContDiffAt ℝ 2 u x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y :=
    (hu.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hD : fderiv ℝ (fun y => f y + g y - h y) =ᶠ[𝓝 x]
      fun y => fderiv ℝ f y + fderiv ℝ g y - fderiv ℝ h y := by
    filter_upwards [e hf, e hg, e hh] with y hfy hgy hhy
    rw [fderiv_fun_sub (hfy.fun_add hgy) hhy, fderiv_fun_add hfy hgy]
  have d {u : E → ℝ} (hu : ContDiffAt ℝ 2 u x) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hDD := hD.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_fun_sub ((d hf).fun_add (d hg)) (d hh), fderiv_fun_add (d hf) (d hg)] at hDD
  ext j k : 1
  simp [complexHessian_apply, realHessian, hDD]
  ring

noncomputable section

private def powers (a b c d : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c + Finsupp.single 3 d

private lemma powers_eq {a b c d e f g h : ℕ} :
    powers a b c d = powers e f g h ↔ a = e ∧ b = f ∧ c = g ∧ d = h := by
  constructor
  · intro H
    have L (i : Fin 4) := DFunLike.congr_fun H i
    simpa [powers, Finsupp.single_apply] using
      And.intro (L 0) (And.intro (L 1) (And.intro (L 2) (L 3)))
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

private def boundary : Finset (Fin 4 →₀ ℕ) :=
  {powers 3 3 0 0, powers 3 1 0 1, powers 1 3 1 0, powers 1 1 1 1,
    powers 1 0 1 3, powers 0 1 3 1, powers 0 0 3 3}

private def exponents : Finset (Fin 4 →₀ ℕ) :=
  insert (powers 3 0 0 3) (insert (powers 0 3 3 0) boundary)

private def examplePoly : MvPolynomial (Fin 4) ℂ :=
  ∑ m ∈ exponents, monomial m 1

private lemma coeff_examplePoly (m : Fin 4 →₀ ℕ) :
    examplePoly.coeff m = if m ∈ exponents then 1 else 0 := by
  simp [examplePoly, coeff_monomial]

private lemma support_examplePoly : examplePoly.support = exponents := by
  ext m
  simp [mem_support_iff, coeff_examplePoly]

private def leftEdge : Set (ℕ × ℕ) := {(0, 6), (1, 4), (2, 2)}
private def rightEdge : Set (ℕ × ℕ) := {(6, 0), (4, 1), (2, 2)}

private lemma diagram : newtonDiagram examplePoly = leftEdge ∪ rightEdge ∪ {(3, 3)} := by
  ext p
  simp [newtonDiagram, support_examplePoly, exponents, boundary, powers,
    leftEdge, rightEdge, or_and_right, exists_or, eq_comm]
  tauto

private lemma extreme_left : IsExtremeEdge examplePoly leftEdge := by
  refine ⟨by rw [diagram]; grind, ⟨(0, 6), by simp [leftEdge], (2, 2),
    by simp [leftEdge], by decide⟩, -2, 6, by norm_num, ?_, ?_⟩
  · norm_num [leftEdge]
  · rw [diagram]
    norm_num [rightEdge, leftEdge]

private lemma extreme_right : IsExtremeEdge examplePoly rightEdge := by
  refine ⟨by rw [diagram]; grind, ⟨(6, 0), by simp [rightEdge], (2, 2),
    by simp [rightEdge], by decide⟩, -(1 / 2), 3, by norm_num, ?_, ?_⟩
  · norm_num [rightEdge]
  · rw [diagram]
    norm_num [rightEdge, leftEdge]

private lemma truncated : truncation examplePoly (leftEdge ∪ rightEdge) =
    ∑ m ∈ boundary, monomial m 1 := by
  classical
  rw [truncation, support_examplePoly]
  refine Finset.sum_congr ?_ fun m hm => ?_
  · norm_num [exponents, boundary, Finset.filter_insert, Finset.filter_singleton,
      leftEdge, rightEdge, powers]
  · simp [coeff_examplePoly, exponents, hm]

local notation "V" => EuclideanSpace ℂ (Fin 2)

private lemma evalZW_add (x : V) (P Q : MvPolynomial (Fin 4) ℂ) :
    evalZW (P + Q) x = evalZW P x + evalZW Q x := by simp [evalZW]

private lemma eval_powers (x : V) (a b c d : ℕ) :
    evalZW (monomial (powers a b c d) 1) x =
      x 0 ^ a * conj (x 0) ^ b * x 1 ^ c * conj (x 1) ^ d := by
  simp only [evalZW, powers, monomial_add_single, map_mul, map_pow, eval_X]
  simp [eval_monomial]

private lemma eval_examplePoly (x : V) : evalZW examplePoly x =
    ((‖x 0 * x 1 + x 0 ^ 3 + x 1 ^ 3‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp [examplePoly, exponents, boundary, Finset.sum_insert, powers_eq]
  simp [evalZW_add, eval_powers]
  ring

private lemma eval_truncated (x : V) :
    (evalZW (truncation examplePoly (leftEdge ∪ rightEdge)) x).re =
      ‖x 0 * x 1 + x 0 ^ 3‖ ^ 2 + ‖x 0 * x 1 + x 1 ^ 3‖ ^ 2 - ‖x 0 * x 1‖ ^ 2 := by
  rw [truncated]
  suffices evalZW (∑ m ∈ boundary, monomial m 1) x =
      ((‖x 0 * x 1 + x 0 ^ 3‖ ^ 2 + ‖x 0 * x 1 + x 1 ^ 3‖ ^ 2 - ‖x 0 * x 1‖ ^ 2 : ℝ) : ℂ) by
    rw [this, Complex.ofReal_re]
  simp only [Complex.ofReal_sub, Complex.ofReal_add, ← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj]
  simp [boundary, Finset.sum_insert, powers_eq]
  simp [evalZW_add, eval_powers]
  ring

private lemma psh_examplePoly : IsPlurisubharmonic examplePoly := by
  constructor
  · intro x
    rw [eval_examplePoly, Complex.ofReal_im]
  · intro x
    have hd (i : Fin 2) : ContDiff ℂ 2 (fun y : V => y i) :=
      (EuclideanSpace.proj i : V →L[ℂ] ℂ).contDiff
    simp only [eval_examplePoly, Complex.ofReal_re]
    rw [complexHessian_norm_sq
      ((((hd 0).mul (hd 1)).add ((hd 0).pow 3)).add ((hd 1).pow 3)).contDiffAt]
    exact Matrix.posSemidef_vecMulVec_self_star _

private def linePoint (t : ℝ) : V := WithLp.toLp 2 ![(t : ℂ), -(t : ℂ)]

private lemma truncated_not_psd (t : ℝ) (ht : t ≠ 0) (ht' : |3 * t| < 1) :
    ¬ (complexHessian (fun y => (evalZW (truncation examplePoly (leftEdge ∪ rightEdge)) y).re)
      (linePoint t)).PosSemidef := by
  intro hp
  have hd (i : Fin 2) : ContDiff ℂ 2 (fun y : V => y i) :=
    (EuclideanSpace.proj i : V →L[ℂ] ℂ).contDiff
  have h₀ := (hd 0).mul (hd 1)
  have h₁ := h₀.add ((hd 0).pow 3)
  have h₂ := h₀.add ((hd 1).pow 3)
  simp only [eval_truncated] at hp
  rw [complexHessian_add_sub ((h₁.restrict_scalars ℝ).norm_sq ℂ).contDiffAt
    ((h₂.restrict_scalars ℝ).norm_sq ℂ).contDiffAt ((h₀.restrict_scalars ℝ).norm_sq ℂ).contDiffAt,
    complexHessian_norm_sq h₁.contDiffAt, complexHessian_norm_sq h₂.contDiffAt,
    complexHessian_norm_sq h₀.contDiffAt] at hp
  have d (i : Fin 2) : HasFDerivAt (fun y : V => y i) (EuclideanSpace.proj i : V →L[ℂ] ℂ)
      (linePoint t) := (EuclideanSpace.proj i : V →L[ℂ] ℂ).hasFDerivAt
  have d₀ := (d 0).fun_mul (d 1)
  rw [(d₀.fun_add ((d 0).pow 3)).fderiv, (d₀.fun_add ((d 1).pow 3)).fderiv, d₀.fderiv] at hp
  have h := (Complex.nonneg_iff.mp
    (hp.dotProduct_mulVec_nonneg ![1 + 3 * (t : ℂ), 1 - 3 * (t : ℂ)])).1
  have hneg : 0 < 18 * t ^ 4 * (1 + 3 * t) * (1 - 3 * t) := by
    obtain ⟨hl, hr⟩ := abs_lt.mp ht'
    have h4 : 0 < t ^ 4 := Even.pow_pos (by decide) ht
    have h5 : 0 < 1 + 3 * t := by linarith
    have h6 : 0 < 1 - 3 * t := by linarith
    positivity
  norm_num [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Fin.sum_univ_two,
    EuclideanSpace.coe_proj, PiLp.single_apply, linePoint, smul_eq_mul, sq] at h
  linarith only [h, hneg]

private lemma no_neighborhood :
    ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ x : V, ‖x‖ < ε →
      (complexHessian (fun y => (evalZW (truncation examplePoly (leftEdge ∪ rightEdge)) y).re)
        x).PosSemidef := by
  rintro ⟨ε, hε, h⟩
  let t := min ε 1 / 4
  have ht : 0 < t := by unfold t; positivity
  have ht' : 3 * t < 1 := by unfold t; linarith [min_le_right ε 1]
  apply truncated_not_psd t ht.ne' (abs_lt.mpr ⟨by linarith, ht'⟩) (h (linePoint t) ?_)
  have hlt : 2 * t < ε := by unfold t; linarith [min_le_left ε 1]
  rw [EuclideanSpace.norm_eq, Real.sqrt_lt (by positivity) hε.le]
  simp [Fin.sum_univ_two, linePoint, Real.norm_of_nonneg ht.le]
  nlinarith

end

/-- There is a real-valued plurisubharmonic polynomial on $\mathbb{C}^2$ with two distinct
extreme edges of its Newton diagram that meet, such that in every neighborhood of the origin
the complex Hessian of the real part of the truncation to their union fails to be positive
semidefinite at some point.

Source: AIM workshop *Emerging applications of complexity for CR mappings*,
[Plurisubharmonic polynomials](https://aimath.org/WWN/crmappings/crmappings.pdf),
Problem 2 (B. Stensønes), remark (not read; unverified). Resolution:
[L. Simon and B. Stensønes, *On Newton diagrams of plurisubharmonic polynomials*,
J. Geom. Anal. (2018), arXiv:1710.01125
(abstract, Definition 3.1, Question 3.6, first item, and §4)][simon2018newton]
(not read; unverified). -/
public theorem neighboringEdgesTruncationPsh_refuted : ¬ neighboringEdgesTruncationPsh := by
  intro h
  apply no_neighborhood
  refine h examplePoly leftEdge rightEdge psh_examplePoly extreme_left extreme_right ?_ ?_
  · intro he
    have : (0, 6) ∈ rightEdge := he ▸ (show (0, 6) ∈ leftEdge by simp [leftEdge])
    simp [rightEdge] at this
  · exact ⟨(2, 2), by simp [leftEdge, rightEdge]⟩

end MathlibExt.Analysis.NeighboringNewtonEdgesAIMSeveralComplexVariablesProblem29Wanted
