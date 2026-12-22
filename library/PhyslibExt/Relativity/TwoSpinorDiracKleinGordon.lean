/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Physlib.Relativity.Fermions.Weyl.Metric

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-spinor form of the Dirac equation

Spinor fields satisfying the two-spinor Dirac equations satisfy the Klein–Gordon equation.

## i. Overview

`WantedExt.Physics.firstPartial` and `WantedExt.Physics.secondPartial` are the first and
second coordinate partials on Minkowski space, `WantedExt.Physics.dalambertian` is the
d'Alembertian, `WantedExt.Physics.pauliMatrix4` and `WantedExt.Physics.sigmaSymbol` are the
unnormalized and normalized spinor symbols, `WantedExt.Physics.nablaDown` and
`WantedExt.Physics.nablaUp` are the lowered and raised spinor coordinate derivatives, and
`WantedExt.Physics.diracUp` and `WantedExt.Physics.diracDown` are the Dirac operators.
The proof applies the Dirac operators to the Dirac equations and uses symmetry of the second
derivative together with the sigma-matrix identities.

## ii. Key results

* `WantedExt.Physics.two_spinor_dirac_klein_gordon`: for `0 < μ` and two-component spinor
  fields `α` and `β` on Minkowski space whose components are all `C^2`, the Dirac equations
  `diracUp α = μ • β` and `diracDown β = -μ • α` imply that every component of `α` and of `β`
  satisfies `□ φ + 2μ² φ = 0` and the Klein–Gordon equation with mass `m = √2 μ`.

## iii. Table of contents

* A. Coordinate derivatives and the Dirac operators
* B. Calculus of the spinor derivatives
* C. Sigma-matrix contractions
* D. The Klein–Gordon equation

## iv. References

R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 1*, Cambridge University Press,
1984, Chapter 4. R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 2*, Cambridge
University Press, 1986. H. K. Dreiner, H. E. Haber and S. P. Martin, "Two-component spinor
techniques and Feynman rules for quantum field theory and supersymmetry", Physics Reports
494 (2010), 1–196, Section 3.2, eq. (3.2.18), and Section 3.1.
-/

open Matrix

@[expose] public section

namespace WantedExt.Physics

/-! ## A. Coordinate derivatives and the Dirac operators -/

/-- First partial derivative of a complex field `φ` on Minkowski space `Fin 4 → ℝ` along
coordinate `i`, as the one-dimensional derivative of `φ` restricted to the coordinate line
through `x`. -/
public noncomputable def firstPartial (i : Fin 4) (φ : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) : ℂ :=
  deriv (fun s => φ (Function.update x i s)) (x i)

/-- Second partial derivative of a complex field `φ` on Minkowski space `Fin 4 → ℝ` along
coordinate `i`, as the iterated one-dimensional derivative of `φ` restricted to the coordinate
line through `x`. -/
public noncomputable def secondPartial (i : Fin 4) (φ : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) : ℂ :=
  deriv (fun t => deriv (fun s => φ (Function.update x i s)) t) (x i)

/-- The d'Alembertian `□ = ∂₀² - ∂₁² - ∂₂² - ∂₃²` on Minkowski space `Fin 4 → ℝ`, with
coordinate `0` as time, encoding the signature `(+, -, -, -)`. -/
public noncomputable def dalambertian (φ : (Fin 4 → ℝ) → ℂ) : (Fin 4 → ℝ) → ℂ :=
  fun x => secondPartial 0 φ x - secondPartial 1 φ x - secondPartial 2 φ x - secondPartial 3 φ x

/-- The identity matrix followed by the three Pauli matrices, `σ₀ = I` and
`σ₁, σ₂, σ₃` the Pauli matrices, as the unnormalized spinor symbols. -/
public noncomputable def pauliMatrix4 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![1, !![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- The normalized Infeld–van der Waerden symbols `σₐ/√2`. -/
public noncomputable def sigmaSymbol (a : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • pauliMatrix4 a

/-- The lowered spinor coordinate derivative `∇_{AA'} = σ_{AA'}^a ∂ₐ` applied to a scalar
field, with the normalized symbols `sigmaSymbol`. -/
public noncomputable def nablaDown (A A' : Fin 2) (φ : (Fin 4 → ℝ) → ℂ) : (Fin 4 → ℝ) → ℂ :=
  fun x => ∑ a : Fin 4, sigmaSymbol a A A' * firstPartial a φ x

/-- The raised spinor coordinate derivative `∇^{AA'} = ε^{AB} ε^{A'B'} ∇_{BB'}` applied to a
scalar field, where the spinor metric `ε^{AB} = ε^{A'B'}` has `ε^{01} = -ε^{10} = 1` and
`ε^{00} = ε^{11} = 0`. -/
public noncomputable def nablaUp (A A' : Fin 2) (φ : (Fin 4 → ℝ) → ℂ) : (Fin 4 → ℝ) → ℂ :=
  fun x => ∑ B : Fin 2, ∑ B' : Fin 2,
    Fermion.metricRaw A B * Fermion.metricRaw A' B' * nablaDown B B' φ x

/-- The Dirac operator `∇^{AA'} α_A` contracting the unprimed index of a two-component
spinor field. -/
public noncomputable def diracUp (α : Fin 2 → (Fin 4 → ℝ) → ℂ) : Fin 2 → (Fin 4 → ℝ) → ℂ :=
  fun A' x => ∑ A : Fin 2, nablaUp A A' (α A) x

/-- The Dirac operator `∇_{AA'} β^{A'}` contracting the primed index of a two-component
spinor field. -/
public noncomputable def diracDown (β : Fin 2 → (Fin 4 → ℝ) → ℂ) : Fin 2 → (Fin 4 → ℝ) → ℂ :=
  fun A x => ∑ A' : Fin 2, nablaDown A A' (β A') x

/-! ## B. Calculus of the spinor derivatives -/

/-- A coordinate partial equals the Fréchet derivative applied to the basis vector. -/
private lemma firstPartial_eq_fderiv (ψ : (Fin 4 → ℝ) → ℂ) (y : Fin 4 → ℝ) (i : Fin 4)
    (hψ : DifferentiableAt ℝ ψ y) :
    firstPartial i ψ y = fderiv ℝ ψ y (Pi.single i 1) := by
  unfold firstPartial
  have hself : (fun s : ℝ => Function.update y i s) (y i) = y :=
    Function.update_eq_self i y
  have hl : HasFDerivAt ψ (fderiv ℝ ψ y) ((fun s : ℝ => Function.update y i s) (y i)) := by
    rw [hself]
    exact hψ.hasFDerivAt
  have hcomp := HasFDerivAt.comp_hasDerivAt (y i) hl (hasDerivAt_update y i (y i))
  exact hcomp.deriv

/-- A coordinate partial of a `C^2` field, as a Fréchet derivative. -/
private lemma firstPartial_eq_fderiv_apply (φ : (Fin 4 → ℝ) → ℂ) (hφ : ContDiff ℝ 2 φ)
    (i : Fin 4) :
    (fun y => firstPartial i φ y)
      = fun y => fderiv ℝ φ y (Pi.single i (1 : ℝ) : Fin 4 → ℝ) := by
  funext y
  exact firstPartial_eq_fderiv φ y i ((hφ.differentiable (by decide)) y)

/-- A coordinate partial of a `C^2` field is differentiable. -/
private lemma differentiableAt_firstPartial (φ : (Fin 4 → ℝ) → ℂ) (hφ : ContDiff ℝ 2 φ)
    (i : Fin 4) (x : Fin 4 → ℝ) :
    DifferentiableAt ℝ (fun y => firstPartial i φ y) x := by
  have hφ1 : ContDiffAt ℝ 1 (fderiv ℝ φ) x :=
    (hφ.contDiffAt).fderiv_right (by decide)
  have hdiff : DifferentiableAt ℝ
      (fun y => fderiv ℝ φ y (Pi.single i (1 : ℝ) : Fin 4 → ℝ)) x :=
    (hφ1.differentiableAt one_ne_zero).clm_apply (differentiableAt_const _)
  rw [firstPartial_eq_fderiv_apply φ hφ i]
  exact hdiff

/-- The Fréchet derivative of a coordinate partial is the flipped second derivative. -/
private lemma fderiv_firstPartial (φ : (Fin 4 → ℝ) → ℂ) (hφ : ContDiff ℝ 2 φ)
    (i : Fin 4) (x : Fin 4 → ℝ) :
    fderiv ℝ (fun y => firstPartial i φ y) x
      = (fderiv ℝ (fderiv ℝ φ) x).flip (Pi.single i (1 : ℝ) : Fin 4 → ℝ) := by
  have hφ1 : ContDiffAt ℝ 1 (fderiv ℝ φ) x :=
    (hφ.contDiffAt).fderiv_right (by decide)
  have hc : DifferentiableAt ℝ (fderiv ℝ φ) x := hφ1.differentiableAt one_ne_zero
  have hu : DifferentiableAt ℝ
      (fun _ : Fin 4 → ℝ => (Pi.single i (1 : ℝ) : Fin 4 → ℝ)) x :=
    differentiableAt_const _
  rw [firstPartial_eq_fderiv_apply φ hφ i, fderiv_clm_apply hc hu]
  have h0 : fderiv ℝ (fun _ : Fin 4 → ℝ => (Pi.single i (1 : ℝ) : Fin 4 → ℝ)) x = 0 :=
    (hasFDerivAt_const _ x).fderiv
  rw [h0]
  simp

/-- Iterated coordinate partials equal the iterated Fréchet derivative. -/
private lemma firstPartial_firstPartial (φ : (Fin 4 → ℝ) → ℂ) (hφ : ContDiff ℝ 2 φ)
    (a b : Fin 4) (x : Fin 4 → ℝ) :
    firstPartial a (fun y => firstPartial b φ y) x
      = fderiv ℝ (fderiv ℝ φ) x (Pi.single a (1 : ℝ) : Fin 4 → ℝ)
        (Pi.single b (1 : ℝ) : Fin 4 → ℝ) := by
  rw [firstPartial_eq_fderiv _ _ _ (differentiableAt_firstPartial φ hφ b x),
    fderiv_firstPartial φ hφ b x]
  rfl

/-- Mixed coordinate partials of a `C^2` field commute. -/
private lemma firstPartial_comm (φ : (Fin 4 → ℝ) → ℂ) (hφ : ContDiff ℝ 2 φ)
    (a b : Fin 4) (x : Fin 4 → ℝ) :
    firstPartial a (fun y => firstPartial b φ y) x
      = firstPartial b (fun y => firstPartial a φ y) x := by
  rw [firstPartial_firstPartial φ hφ a b x, firstPartial_firstPartial φ hφ b a x]
  exact ContDiffAt.isSymmSndFDerivAt (hφ.contDiffAt) (by simp) _ _

/-- The diagonal second partial equals `secondPartial`. -/
private lemma firstPartial_diag (φ : (Fin 4 → ℝ) → ℂ) (a : Fin 4) (x : Fin 4 → ℝ) :
    firstPartial a (fun y => firstPartial a φ y) x = secondPartial a φ x := by
  have hpt : ∀ s : ℝ, firstPartial a φ (Function.update x a s)
      = deriv (fun s' => φ (Function.update x a s')) s := by
    intro s
    simp only [firstPartial, Function.update_idem, Function.update_self]
  change deriv (fun s : ℝ => (fun y : Fin 4 → ℝ => firstPartial a φ y) (Function.update x a s))
      (x a)
    = deriv (fun t : ℝ => deriv (fun s : ℝ => φ (Function.update x a s)) t) (x a)
  have hfun : (fun s : ℝ => (fun y : Fin 4 → ℝ => firstPartial a φ y) (Function.update x a s))
      = fun t : ℝ => deriv (fun s : ℝ => φ (Function.update x a s)) t := by
    funext s
    exact hpt s
  rw [hfun]

/-- Restriction of a differentiable field to a coordinate line is differentiable. -/
private lemma differentiableAt_restrict (ψ : (Fin 4 → ℝ) → ℂ) (a : Fin 4) (x : Fin 4 → ℝ)
    (hψ : DifferentiableAt ℝ ψ x) :
    DifferentiableAt ℝ (fun s : ℝ => ψ (Function.update x a s)) (x a) := by
  have hself : (fun s : ℝ => Function.update x a s) (x a) = x :=
    Function.update_eq_self a x
  have hl : HasFDerivAt ψ (fderiv ℝ ψ x)
      ((fun s : ℝ => Function.update x a s) (x a)) := by
    rw [hself]
    exact hψ.hasFDerivAt
  exact (HasFDerivAt.comp_hasDerivAt (x a) hl (hasDerivAt_update x a (x a))).differentiableAt

/-- `firstPartial` commutes with complex scalar multiples. -/
private lemma firstPartial_smul (c : ℂ) (ψ : (Fin 4 → ℝ) → ℂ) (a : Fin 4) (x : Fin 4 → ℝ)
    (hψ : DifferentiableAt ℝ ψ x) :
    firstPartial a (c • ψ) x = c • firstPartial a ψ x := by
  unfold firstPartial
  exact (HasDerivAt.const_smul c (differentiableAt_restrict ψ a x hψ).hasDerivAt).deriv

/-- `firstPartial` distributes over finite sums of fields. -/
private lemma firstPartial_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin 4 → ℝ) → ℂ)
    (a : Fin 4) (x : Fin 4 → ℝ) (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    firstPartial a (∑ i ∈ s, f i) x = ∑ i ∈ s, firstPartial a (f i) x := by
  unfold firstPartial
  have e : (fun s_ : ℝ => (∑ i ∈ s, f i) (Function.update x a s_))
      = (fun s_ : ℝ => ∑ i ∈ s, (f i) (Function.update x a s_)) := by
    funext s_
    exact Finset.sum_apply _ _ _
  rw [e]
  exact deriv_fun_sum (fun i hi => differentiableAt_restrict (f i) a x (hf i hi))

/-- `nablaDown`, as a sum of scalar multiples of partials. -/
private lemma nablaDown_eq_sum (A A' : Fin 2) (φ : (Fin 4 → ℝ) → ℂ) :
    nablaDown A A' φ
      = ∑ a : Fin 4, (sigmaSymbol a A A') • (fun y => firstPartial a φ y) := by
  funext x
  simp [nablaDown, smul_eq_mul]

/-- `nablaUp`, as a sum of scalar multiples of `nablaDown`. -/
private lemma nablaUp_eq_sum (A A' : Fin 2) (φ : (Fin 4 → ℝ) → ℂ) :
    nablaUp A A' φ = ∑ B : Fin 2, ∑ B' : Fin 2,
      (Fermion.metricRaw A B * Fermion.metricRaw A' B') • nablaDown B B' φ := by
  funext x
  simp [nablaUp, smul_eq_mul]

/-- `diracUp`, as a sum of `nablaUp` terms. -/
private lemma diracUp_eq_sum (α : Fin 2 → (Fin 4 → ℝ) → ℂ) (A' : Fin 2) :
    diracUp α A' = ∑ A : Fin 2, nablaUp A A' (α A) := by
  funext x
  simp [diracUp]

/-- `diracDown`, as a sum of `nablaDown` terms. -/
private lemma diracDown_eq_sum (β : Fin 2 → (Fin 4 → ℝ) → ℂ) (A : Fin 2) :
    diracDown β A = ∑ A' : Fin 2, nablaDown A A' (β A') := by
  funext x
  simp [diracDown]

/-- `nablaDown` of a `C^2` field is differentiable. -/
private lemma differentiableAt_nablaDown (φ : (Fin 4 → ℝ) → ℂ) (hφ : ContDiff ℝ 2 φ)
    (A A' : Fin 2) (x : Fin 4 → ℝ) :
    DifferentiableAt ℝ (nablaDown A A' φ) x := by
  rw [nablaDown_eq_sum]
  exact DifferentiableAt.sum (fun a _ =>
    (differentiableAt_firstPartial φ hφ a x).const_smul _)

/-- `nablaUp` of a `C^2` field is differentiable. -/
private lemma differentiableAt_nablaUp (φ : (Fin 4 → ℝ) → ℂ) (hφ : ContDiff ℝ 2 φ)
    (A A' : Fin 2) (x : Fin 4 → ℝ) :
    DifferentiableAt ℝ (nablaUp A A' φ) x := by
  rw [nablaUp_eq_sum]
  exact DifferentiableAt.sum (fun B _ => DifferentiableAt.sum (fun B' _ =>
    (differentiableAt_nablaDown φ hφ B B' x).const_smul _))

/-- `nablaDown` commutes with complex scalar multiples. -/
private lemma nablaDown_smul (B A' : Fin 2) (c : ℂ) (ψ : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ)
    (hψ : DifferentiableAt ℝ ψ x) :
    nablaDown B A' (c • ψ) x = c * nablaDown B A' ψ x := by
  simp only [nablaDown, firstPartial_smul _ _ _ _ hψ, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => by ring)

/-- `nablaDown` distributes over finite sums of fields. -/
private lemma nablaDown_sum {ι : Type*} (B A' : Fin 2) (s : Finset ι)
    (f : ι → (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    nablaDown B A' (∑ i ∈ s, f i) x = ∑ i ∈ s, nablaDown B A' (f i) x := by
  simp only [nablaDown, firstPartial_sum _ _ _ _ hf, Finset.mul_sum]
  exact Finset.sum_comm

/-- `nablaUp` commutes with complex scalar multiples. -/
private lemma nablaUp_smul (B B' : Fin 2) (c : ℂ) (ψ : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ)
    (hψ : DifferentiableAt ℝ ψ x) :
    nablaUp B B' (c • ψ) x = c * nablaUp B B' ψ x := by
  simp only [nablaUp, nablaDown_smul _ _ _ _ _ hψ, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun C _ =>
    Finset.sum_congr rfl (fun C' _ => by ring))

/-- `nablaUp` distributes over finite sums of fields. -/
private lemma nablaUp_sum {ι : Type*} (B B' : Fin 2) (s : Finset ι)
    (f : ι → (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    nablaUp B B' (∑ i ∈ s, f i) x = ∑ i ∈ s, nablaUp B B' (f i) x := by
  have e : ∀ C C' : Fin 2, (Fermion.metricRaw B C * Fermion.metricRaw B' C')
        * nablaDown C C' (∑ i ∈ s, f i) x
      = ∑ i ∈ s, (Fermion.metricRaw B C * Fermion.metricRaw B' C')
        * nablaDown C C' (f i) x := by
    intro C C'
    rw [nablaDown_sum _ _ _ _ _ hf, Finset.mul_sum]
  simp only [nablaUp, e]
  rw [Finset.sum_congr rfl (fun C _ => Finset.sum_comm)]
  exact Finset.sum_comm

/-! ## C. Sigma-matrix contractions -/

/-- The Minkowski signature factor: `+1` for time, `-1` for space. -/
private def eta : Fin 4 → ℂ := fun a => if a = 0 then 1 else -1

/-- The spinor contraction coefficient for `key1`. -/
private noncomputable def M1 (a b : Fin 4) (A B : Fin 2) : ℂ :=
  ∑ A' : Fin 2, ∑ C : Fin 2, ∑ C' : Fin 2,
    sigmaSymbol a B A' * Fermion.metricRaw A C * Fermion.metricRaw A' C'
      * sigmaSymbol b C C'

/-- The spinor contraction coefficient for `key2`. -/
private noncomputable def M2 (c d : Fin 4) (B' A' : Fin 2) : ℂ :=
  ∑ B : Fin 2, ∑ C : Fin 2, ∑ C' : Fin 2,
    Fermion.metricRaw B C * Fermion.metricRaw B' C' * sigmaSymbol c C C'
      * sigmaSymbol d B A'

/-- The square of the symbol normalization factor is one half. -/
private lemma sqrt2_inv_sq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
  have hsqrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast hsqrt
  have hinv : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ :=
    Complex.ofReal_inv _
  rw [hinv]
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    exact_mod_cast ne_of_gt hpos
  field_simp
  rw [h2]

/-- The symmetrized `M1` contraction gives the signature times a Kronecker delta. -/
private lemma M1_symm (a b : Fin 4) (A B : Fin 2) :
    M1 a b A B + M1 b a A B
      = (if a = b then eta a else 0) * (if A = B then (1 : ℂ) else 0) := by
  have hq2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := sqrt2_inv_sq
  fin_cases a, b, A, B <;>
    simp only [M1, sigmaSymbol, Matrix.smul_apply, Matrix.of_apply, pauliMatrix4,
      Fermion.metricRaw, Fin.sum_univ_two, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one,
      smul_eq_mul, eta, ite_true, ite_false, Matrix.one_apply, Fin.reduceFinMk,
      Fin.isValue, Fin.reduceEq] <;>
    set q : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) with hqdef <;>
    ring_nf <;>
    simp only [hq2] <;>
    simp [pow_two, Complex.I_mul_I]

/-- The symmetrized `M2` contraction gives the signature times a Kronecker delta. -/
private lemma M2_symm (c d : Fin 4) (B' A' : Fin 2) :
    M2 c d B' A' + M2 d c B' A'
      = (if c = d then eta c else 0) * (if A' = B' then (1 : ℂ) else 0) := by
  have hq2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := sqrt2_inv_sq
  fin_cases c, d, B', A' <;>
    simp only [M2, sigmaSymbol, Matrix.smul_apply, Matrix.of_apply, pauliMatrix4,
      Fermion.metricRaw, Fin.sum_univ_two, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one,
      smul_eq_mul, eta, ite_true, ite_false, Matrix.one_apply, Fin.reduceFinMk,
      Fin.isValue, Fin.reduceEq] <;>
    set q : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) with hqdef <;>
    ring_nf <;>
    simp only [hq2] <;>
    simp [pow_two, Complex.I_mul_I]

/-- The signature-weighted sum of diagonal second partials is the d'Alembertian. -/
private lemma sum_eta_secondPartial (φ : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) :
    (∑ a : Fin 4, eta a * secondPartial a φ x) = dalambertian φ x := by
  simp [Fin.sum_univ_four, eta, dalambertian]
  ring

/-- Expansion of the `diracDown`-of-`diracUp` contraction into second partials. -/
private lemma key1_expand (φ : (Fin 4 → ℝ) → ℂ) (hφ : ContDiff ℝ 2 φ)
    (A B : Fin 2) (x : Fin 4 → ℝ) :
    (∑ A' : Fin 2, nablaDown B A' (nablaUp A A' φ) x)
      = ∑ a : Fin 4, ∑ b : Fin 4,
        M1 a b A B * firstPartial a (fun y => firstPartial b φ y) x := by
  have h1 : ∀ A' : Fin 2, nablaDown B A' (nablaUp A A' φ) x
      = ∑ C : Fin 2, ∑ C' : Fin 2, (Fermion.metricRaw A C * Fermion.metricRaw A' C')
        * nablaDown B A' (nablaDown C C' φ) x := by
    intro A'
    calc nablaDown B A' (nablaUp A A' φ) x
        = nablaDown B A' (∑ C : Fin 2, ∑ C' : Fin 2,
            (Fermion.metricRaw A C * Fermion.metricRaw A' C')
              • nablaDown C C' φ) x := by
          rw [nablaUp_eq_sum A A' φ]
      _ = ∑ C : Fin 2, nablaDown B A' (∑ C' : Fin 2,
            (Fermion.metricRaw A C * Fermion.metricRaw A' C')
              • nablaDown C C' φ) x := by
          exact nablaDown_sum B A' _ _ x (fun C _ =>
            DifferentiableAt.sum (fun C' _ =>
              (differentiableAt_nablaDown φ hφ C C' x).const_smul _))
      _ = ∑ C : Fin 2, ∑ C' : Fin 2, (Fermion.metricRaw A C * Fermion.metricRaw A' C')
            * nablaDown B A' (nablaDown C C' φ) x := by
          refine Finset.sum_congr rfl (fun C _ => ?_)
          rw [nablaDown_sum B A' _ _ x (fun C' _ =>
            (differentiableAt_nablaDown φ hφ C C' x).const_smul _)]
          refine Finset.sum_congr rfl (fun C' _ => ?_)
          exact nablaDown_smul B A' _ _ x (differentiableAt_nablaDown φ hφ C C' x)
  have h2 : ∀ A' C C' : Fin 2, nablaDown B A' (nablaDown C C' φ) x
      = ∑ b : Fin 4, ∑ a : Fin 4,
        sigmaSymbol b C C' * (sigmaSymbol a B A'
          * firstPartial a (fun y => firstPartial b φ y) x) := by
    intro A' C C'
    calc nablaDown B A' (nablaDown C C' φ) x
        = nablaDown B A' (∑ b : Fin 4,
            (sigmaSymbol b C C') • (fun y => firstPartial b φ y)) x := by
          rw [nablaDown_eq_sum C C' φ]
      _ = ∑ b : Fin 4, nablaDown B A'
            ((sigmaSymbol b C C') • (fun y => firstPartial b φ y)) x := by
          exact nablaDown_sum B A' _ _ x (fun b _ =>
            (differentiableAt_firstPartial φ hφ b x).const_smul _)
      _ = ∑ b : Fin 4, ∑ a : Fin 4,
            sigmaSymbol b C C' * (sigmaSymbol a B A'
              * firstPartial a (fun y => firstPartial b φ y) x) := by
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [nablaDown_smul B A' _ _ x (differentiableAt_firstPartial φ hφ b x)]
          simp only [nablaDown, Finset.mul_sum]
  have body : ∀ A' : Fin 2, nablaDown B A' (nablaUp A A' φ) x
      = ∑ C : Fin 2, ∑ C' : Fin 2, ∑ b : Fin 4, ∑ a : Fin 4,
        (sigmaSymbol a B A' * Fermion.metricRaw A C * Fermion.metricRaw A' C'
          * sigmaSymbol b C C')
          * firstPartial a (fun y => firstPartial b φ y) x := by
    intro A'
    rw [h1 A']
    refine Finset.sum_congr rfl (fun C _ => Finset.sum_congr rfl (fun C' _ => ?_))
    rw [h2 A' C C']
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => ?_))
    ring
  rw [Finset.sum_congr rfl (fun A' _ => body A')]
  have s1 : (∑ A' : Fin 2, ∑ C : Fin 2, ∑ C' : Fin 2, ∑ b : Fin 4, ∑ a : Fin 4,
          (sigmaSymbol a B A' * Fermion.metricRaw A C * Fermion.metricRaw A' C'
            * sigmaSymbol b C C')
            * firstPartial a (fun y => firstPartial b φ y) x)
      = (∑ A' : Fin 2, ∑ C : Fin 2, ∑ C' : Fin 2, ∑ a : Fin 4, ∑ b : Fin 4,
          (sigmaSymbol a B A' * Fermion.metricRaw A C * Fermion.metricRaw A' C'
            * sigmaSymbol b C C')
            * firstPartial a (fun y => firstPartial b φ y) x) :=
    Finset.sum_congr rfl (fun A' _ => Finset.sum_congr rfl (fun C _ =>
      Finset.sum_congr rfl (fun C' _ => Finset.sum_comm)))
  have s2 : (∑ A' : Fin 2, ∑ C : Fin 2, ∑ C' : Fin 2, ∑ a : Fin 4, ∑ b : Fin 4,
          (sigmaSymbol a B A' * Fermion.metricRaw A C * Fermion.metricRaw A' C'
            * sigmaSymbol b C C')
            * firstPartial a (fun y => firstPartial b φ y) x)
      = (∑ A' : Fin 2, ∑ C : Fin 2, ∑ a : Fin 4, ∑ C' : Fin 2, ∑ b : Fin 4,
          (sigmaSymbol a B A' * Fermion.metricRaw A C * Fermion.metricRaw A' C'
            * sigmaSymbol b C C')
            * firstPartial a (fun y => firstPartial b φ y) x) :=
    Finset.sum_congr rfl (fun A' _ => Finset.sum_congr rfl (fun C _ => Finset.sum_comm))
  have s3 : (∑ A' : Fin 2, ∑ C : Fin 2, ∑ a : Fin 4, ∑ C' : Fin 2, ∑ b : Fin 4,
          (sigmaSymbol a B A' * Fermion.metricRaw A C * Fermion.metricRaw A' C'
            * sigmaSymbol b C C')
            * firstPartial a (fun y => firstPartial b φ y) x)
      = (∑ A' : Fin 2, ∑ a : Fin 4, ∑ C : Fin 2, ∑ C' : Fin 2, ∑ b : Fin 4,
          (sigmaSymbol a B A' * Fermion.metricRaw A C * Fermion.metricRaw A' C'
            * sigmaSymbol b C C')
            * firstPartial a (fun y => firstPartial b φ y) x) :=
    Finset.sum_congr rfl (fun A' _ => Finset.sum_comm)
  have s4 : (∑ A' : Fin 2, ∑ a : Fin 4, ∑ C : Fin 2, ∑ C' : Fin 2, ∑ b : Fin 4,
          (sigmaSymbol a B A' * Fermion.metricRaw A C * Fermion.metricRaw A' C'
            * sigmaSymbol b C C')
            * firstPartial a (fun y => firstPartial b φ y) x)
      = (∑ a : Fin 4, ∑ A' : Fin 2, ∑ C : Fin 2, ∑ C' : Fin 2, ∑ b : Fin 4,
          (sigmaSymbol a B A' * Fermion.metricRaw A C * Fermion.metricRaw A' C'
            * sigmaSymbol b C C')
            * firstPartial a (fun y => firstPartial b φ y) x) :=
    Finset.sum_comm
  have s5 : (∑ a : Fin 4, ∑ A' : Fin 2, ∑ C : Fin 2, ∑ C' : Fin 2, ∑ b : Fin 4,
          (sigmaSymbol a B A' * Fermion.metricRaw A C * Fermion.metricRaw A' C'
            * sigmaSymbol b C C')
            * firstPartial a (fun y => firstPartial b φ y) x)
      = (∑ a : Fin 4, ∑ A' : Fin 2, ∑ C : Fin 2, ∑ b : Fin 4, ∑ C' : Fin 2,
          (sigmaSymbol a B A' * Fermion.metricRaw A C * Fermion.metricRaw A' C'
            * sigmaSymbol b C C')
            * firstPartial a (fun y => firstPartial b φ y) x) :=
    Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun A' _ =>
      Finset.sum_congr rfl (fun C _ => Finset.sum_comm)))
  have s6 : (∑ a : Fin 4, ∑ A' : Fin 2, ∑ C : Fin 2, ∑ b : Fin 4, ∑ C' : Fin 2,
          (sigmaSymbol a B A' * Fermion.metricRaw A C * Fermion.metricRaw A' C'
            * sigmaSymbol b C C')
            * firstPartial a (fun y => firstPartial b φ y) x)
      = (∑ a : Fin 4, ∑ A' : Fin 2, ∑ b : Fin 4, ∑ C : Fin 2, ∑ C' : Fin 2,
          (sigmaSymbol a B A' * Fermion.metricRaw A C * Fermion.metricRaw A' C'
            * sigmaSymbol b C C')
            * firstPartial a (fun y => firstPartial b φ y) x) :=
    Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun A' _ => Finset.sum_comm))
  have s7 : (∑ a : Fin 4, ∑ A' : Fin 2, ∑ b : Fin 4, ∑ C : Fin 2, ∑ C' : Fin 2,
          (sigmaSymbol a B A' * Fermion.metricRaw A C * Fermion.metricRaw A' C'
            * sigmaSymbol b C C')
            * firstPartial a (fun y => firstPartial b φ y) x)
      = (∑ a : Fin 4, ∑ b : Fin 4, ∑ A' : Fin 2, ∑ C : Fin 2, ∑ C' : Fin 2,
          (sigmaSymbol a B A' * Fermion.metricRaw A C * Fermion.metricRaw A' C'
            * sigmaSymbol b C C')
            * firstPartial a (fun y => firstPartial b φ y) x) :=
    Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
  rw [s1, s2, s3, s4, s5, s6, s7]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  unfold M1
  simp only [← Finset.sum_mul]

/-- The `diracDown`-of-`diracUp` contraction is half the d'Alembertian on the diagonal. -/
private lemma key1 (φ : (Fin 4 → ℝ) → ℂ) (hφ : ContDiff ℝ 2 φ) (A B : Fin 2)
    (x : Fin 4 → ℝ) :
    (∑ A' : Fin 2, nablaDown B A' (nablaUp A A' φ) x)
      = (if A = B then 2⁻¹ * dalambertian φ x else 0) := by
  rw [key1_expand φ hφ A B x]
  have hcomm : ∀ a b : Fin 4, firstPartial b (fun y => firstPartial a φ y) x
      = firstPartial a (fun y => firstPartial b φ y) x :=
    fun a b => firstPartial_comm φ hφ b a x
  have hSS' : (∑ a : Fin 4, ∑ b : Fin 4,
          M1 a b A B * firstPartial b (fun y => firstPartial a φ y) x)
      = ∑ a : Fin 4, ∑ b : Fin 4,
        M1 a b A B * firstPartial a (fun y => firstPartial b φ y) x :=
    Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by rw [hcomm a b]))
  have hreindex : (∑ a : Fin 4, ∑ b : Fin 4,
          M1 a b A B * firstPartial b (fun y => firstPartial a φ y) x)
      = ∑ a : Fin 4, ∑ b : Fin 4,
        M1 b a A B * firstPartial a (fun y => firstPartial b φ y) x :=
    Finset.sum_comm
  have hadd : (∑ a : Fin 4, ∑ b : Fin 4,
          M1 a b A B * firstPartial a (fun y => firstPartial b φ y) x)
        + (∑ a : Fin 4, ∑ b : Fin 4,
          M1 b a A B * firstPartial a (fun y => firstPartial b φ y) x)
      = ∑ a : Fin 4, ∑ b : Fin 4, (M1 a b A B + M1 b a A B)
        * firstPartial a (fun y => firstPartial b φ y) x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    ring
  have hS'eq : (∑ a : Fin 4, ∑ b : Fin 4,
          M1 b a A B * firstPartial a (fun y => firstPartial b φ y) x)
      = ∑ a : Fin 4, ∑ b : Fin 4,
        M1 a b A B * firstPartial a (fun y => firstPartial b φ y) x :=
    hreindex.symm.trans hSS'
  have h2S : (∑ a : Fin 4, ∑ b : Fin 4,
          M1 a b A B * firstPartial a (fun y => firstPartial b φ y) x)
        + (∑ a : Fin 4, ∑ b : Fin 4,
          M1 a b A B * firstPartial a (fun y => firstPartial b φ y) x)
      = ∑ a : Fin 4, ∑ b : Fin 4, (M1 a b A B + M1 b a A B)
        * firstPartial a (fun y => firstPartial b φ y) x := by
    have e := hadd
    rw [hS'eq] at e
    exact e
  have hmat : ∀ a b : Fin 4, (M1 a b A B + M1 b a A B)
        * firstPartial a (fun y => firstPartial b φ y) x
      = ((if a = b then eta a else 0) * (if A = B then (1 : ℂ) else 0))
        * firstPartial a (fun y => firstPartial b φ y) x := by
    intro a b
    rw [M1_symm]
  have hdiag : ∀ a : Fin 4, firstPartial a (fun y => firstPartial a φ y) x
      = secondPartial a φ x :=
    fun a => firstPartial_diag φ a x
  have heval : (∑ a : Fin 4, ∑ b : Fin 4, (M1 a b A B + M1 b a A B)
          * firstPartial a (fun y => firstPartial b φ y) x)
      = (if A = B then dalambertian φ x else 0) := by
    simp only [hmat]
    by_cases hAB : A = B
    · simp only [ite_eq_left hAB, mul_one, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, hdiag]
      exact sum_eta_secondPartial φ x
    · simp only [ite_eq_right hAB, mul_zero, zero_mul, Finset.sum_const_zero]
  have hfin : (∑ a : Fin 4, ∑ b : Fin 4,
          M1 a b A B * firstPartial a (fun y => firstPartial b φ y) x)
      = 2⁻¹ * ((∑ a : Fin 4, ∑ b : Fin 4,
          M1 a b A B * firstPartial a (fun y => firstPartial b φ y) x)
        + (∑ a : Fin 4, ∑ b : Fin 4,
          M1 a b A B * firstPartial a (fun y => firstPartial b φ y) x)) := by
    ring
  rw [hfin, h2S, heval]
  by_cases hAB : A = B
  · simp [hAB]
  · simp [hAB]

/-- Expansion of the `diracUp`-of-`diracDown` contraction into second partials. -/
private lemma key2_expand (φ : (Fin 4 → ℝ) → ℂ) (hφ : ContDiff ℝ 2 φ)
    (A' B' : Fin 2) (x : Fin 4 → ℝ) :
    (∑ B : Fin 2, nablaUp B B' (nablaDown B A' φ) x)
      = ∑ c : Fin 4, ∑ d : Fin 4,
        M2 c d B' A' * firstPartial c (fun y => firstPartial d φ y) x := by
  have h1' : ∀ B : Fin 2, nablaUp B B' (nablaDown B A' φ) x
      = ∑ C : Fin 2, ∑ C' : Fin 2, (Fermion.metricRaw B C * Fermion.metricRaw B' C')
        * nablaDown C C' (nablaDown B A' φ) x :=
    fun B => rfl
  have h2' : ∀ B C C' : Fin 2, nablaDown C C' (nablaDown B A' φ) x
      = ∑ d : Fin 4, ∑ c : Fin 4,
        sigmaSymbol d B A' * (sigmaSymbol c C C'
          * firstPartial c (fun y => firstPartial d φ y) x) := by
    intro B C C'
    calc nablaDown C C' (nablaDown B A' φ) x
        = nablaDown C C' (∑ d : Fin 4,
            (sigmaSymbol d B A') • (fun y => firstPartial d φ y)) x := by
          rw [nablaDown_eq_sum B A' φ]
      _ = ∑ d : Fin 4, nablaDown C C'
            ((sigmaSymbol d B A') • (fun y => firstPartial d φ y)) x := by
          exact nablaDown_sum C C' _ _ x (fun d _ =>
            (differentiableAt_firstPartial φ hφ d x).const_smul _)
      _ = ∑ d : Fin 4, ∑ c : Fin 4,
            sigmaSymbol d B A' * (sigmaSymbol c C C'
              * firstPartial c (fun y => firstPartial d φ y) x) := by
          refine Finset.sum_congr rfl (fun d _ => ?_)
          rw [nablaDown_smul C C' _ _ x (differentiableAt_firstPartial φ hφ d x)]
          simp only [nablaDown, Finset.mul_sum]
  have body' : ∀ B : Fin 2, nablaUp B B' (nablaDown B A' φ) x
      = ∑ C : Fin 2, ∑ C' : Fin 2, ∑ d : Fin 4, ∑ c : Fin 4,
        (Fermion.metricRaw B C * Fermion.metricRaw B' C' * sigmaSymbol c C C'
          * sigmaSymbol d B A')
          * firstPartial c (fun y => firstPartial d φ y) x := by
    intro B
    rw [h1' B]
    refine Finset.sum_congr rfl (fun C _ => Finset.sum_congr rfl (fun C' _ => ?_))
    rw [h2' B C C']
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun c _ => ?_))
    ring
  rw [Finset.sum_congr rfl (fun B _ => body' B)]
  have t1 : (∑ B : Fin 2, ∑ C : Fin 2, ∑ C' : Fin 2, ∑ d : Fin 4, ∑ c : Fin 4,
          (Fermion.metricRaw B C * Fermion.metricRaw B' C' * sigmaSymbol c C C'
            * sigmaSymbol d B A')
            * firstPartial c (fun y => firstPartial d φ y) x)
      = (∑ B : Fin 2, ∑ C : Fin 2, ∑ C' : Fin 2, ∑ c : Fin 4, ∑ d : Fin 4,
          (Fermion.metricRaw B C * Fermion.metricRaw B' C' * sigmaSymbol c C C'
            * sigmaSymbol d B A')
            * firstPartial c (fun y => firstPartial d φ y) x) :=
    Finset.sum_congr rfl (fun B _ => Finset.sum_congr rfl (fun C _ =>
      Finset.sum_congr rfl (fun C' _ => Finset.sum_comm)))
  have t2 : (∑ B : Fin 2, ∑ C : Fin 2, ∑ C' : Fin 2, ∑ c : Fin 4, ∑ d : Fin 4,
          (Fermion.metricRaw B C * Fermion.metricRaw B' C' * sigmaSymbol c C C'
            * sigmaSymbol d B A')
            * firstPartial c (fun y => firstPartial d φ y) x)
      = (∑ B : Fin 2, ∑ C : Fin 2, ∑ c : Fin 4, ∑ C' : Fin 2, ∑ d : Fin 4,
          (Fermion.metricRaw B C * Fermion.metricRaw B' C' * sigmaSymbol c C C'
            * sigmaSymbol d B A')
            * firstPartial c (fun y => firstPartial d φ y) x) :=
    Finset.sum_congr rfl (fun B _ => Finset.sum_congr rfl (fun C _ => Finset.sum_comm))
  have t3 : (∑ B : Fin 2, ∑ C : Fin 2, ∑ c : Fin 4, ∑ C' : Fin 2, ∑ d : Fin 4,
          (Fermion.metricRaw B C * Fermion.metricRaw B' C' * sigmaSymbol c C C'
            * sigmaSymbol d B A')
            * firstPartial c (fun y => firstPartial d φ y) x)
      = (∑ B : Fin 2, ∑ c : Fin 4, ∑ C : Fin 2, ∑ C' : Fin 2, ∑ d : Fin 4,
          (Fermion.metricRaw B C * Fermion.metricRaw B' C' * sigmaSymbol c C C'
            * sigmaSymbol d B A')
            * firstPartial c (fun y => firstPartial d φ y) x) :=
    Finset.sum_congr rfl (fun B _ => Finset.sum_comm)
  have t4 : (∑ B : Fin 2, ∑ c : Fin 4, ∑ C : Fin 2, ∑ C' : Fin 2, ∑ d : Fin 4,
          (Fermion.metricRaw B C * Fermion.metricRaw B' C' * sigmaSymbol c C C'
            * sigmaSymbol d B A')
            * firstPartial c (fun y => firstPartial d φ y) x)
      = (∑ c : Fin 4, ∑ B : Fin 2, ∑ C : Fin 2, ∑ C' : Fin 2, ∑ d : Fin 4,
          (Fermion.metricRaw B C * Fermion.metricRaw B' C' * sigmaSymbol c C C'
            * sigmaSymbol d B A')
            * firstPartial c (fun y => firstPartial d φ y) x) :=
    Finset.sum_comm
  have t5 : (∑ c : Fin 4, ∑ B : Fin 2, ∑ C : Fin 2, ∑ C' : Fin 2, ∑ d : Fin 4,
          (Fermion.metricRaw B C * Fermion.metricRaw B' C' * sigmaSymbol c C C'
            * sigmaSymbol d B A')
            * firstPartial c (fun y => firstPartial d φ y) x)
      = (∑ c : Fin 4, ∑ B : Fin 2, ∑ C : Fin 2, ∑ d : Fin 4, ∑ C' : Fin 2,
          (Fermion.metricRaw B C * Fermion.metricRaw B' C' * sigmaSymbol c C C'
            * sigmaSymbol d B A')
            * firstPartial c (fun y => firstPartial d φ y) x) :=
    Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun B _ =>
      Finset.sum_congr rfl (fun C _ => Finset.sum_comm)))
  have t6 : (∑ c : Fin 4, ∑ B : Fin 2, ∑ C : Fin 2, ∑ d : Fin 4, ∑ C' : Fin 2,
          (Fermion.metricRaw B C * Fermion.metricRaw B' C' * sigmaSymbol c C C'
            * sigmaSymbol d B A')
            * firstPartial c (fun y => firstPartial d φ y) x)
      = (∑ c : Fin 4, ∑ B : Fin 2, ∑ d : Fin 4, ∑ C : Fin 2, ∑ C' : Fin 2,
          (Fermion.metricRaw B C * Fermion.metricRaw B' C' * sigmaSymbol c C C'
            * sigmaSymbol d B A')
            * firstPartial c (fun y => firstPartial d φ y) x) :=
    Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun B _ => Finset.sum_comm))
  have t7 : (∑ c : Fin 4, ∑ B : Fin 2, ∑ d : Fin 4, ∑ C : Fin 2, ∑ C' : Fin 2,
          (Fermion.metricRaw B C * Fermion.metricRaw B' C' * sigmaSymbol c C C'
            * sigmaSymbol d B A')
            * firstPartial c (fun y => firstPartial d φ y) x)
      = (∑ c : Fin 4, ∑ d : Fin 4, ∑ B : Fin 2, ∑ C : Fin 2, ∑ C' : Fin 2,
          (Fermion.metricRaw B C * Fermion.metricRaw B' C' * sigmaSymbol c C C'
            * sigmaSymbol d B A')
            * firstPartial c (fun y => firstPartial d φ y) x) :=
    Finset.sum_congr rfl (fun c _ => Finset.sum_comm)
  rw [t1, t2, t3, t4, t5, t6, t7]
  refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))
  unfold M2
  simp only [← Finset.sum_mul]

/-- The `diracUp`-of-`diracDown` contraction is half the d'Alembertian on the diagonal. -/
private lemma key2 (φ : (Fin 4 → ℝ) → ℂ) (hφ : ContDiff ℝ 2 φ) (A' B' : Fin 2)
    (x : Fin 4 → ℝ) :
    (∑ B : Fin 2, nablaUp B B' (nablaDown B A' φ) x)
      = (if A' = B' then 2⁻¹ * dalambertian φ x else 0) := by
  rw [key2_expand φ hφ A' B' x]
  have hcomm : ∀ c d : Fin 4, firstPartial d (fun y => firstPartial c φ y) x
      = firstPartial c (fun y => firstPartial d φ y) x :=
    fun c d => firstPartial_comm φ hφ d c x
  have hSS' : (∑ c : Fin 4, ∑ d : Fin 4,
          M2 c d B' A' * firstPartial d (fun y => firstPartial c φ y) x)
      = ∑ c : Fin 4, ∑ d : Fin 4,
        M2 c d B' A' * firstPartial c (fun y => firstPartial d φ y) x :=
    Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => by rw [hcomm c d]))
  have hreindex : (∑ c : Fin 4, ∑ d : Fin 4,
          M2 c d B' A' * firstPartial d (fun y => firstPartial c φ y) x)
      = ∑ c : Fin 4, ∑ d : Fin 4,
        M2 d c B' A' * firstPartial c (fun y => firstPartial d φ y) x :=
    Finset.sum_comm
  have hadd : (∑ c : Fin 4, ∑ d : Fin 4,
          M2 c d B' A' * firstPartial c (fun y => firstPartial d φ y) x)
        + (∑ c : Fin 4, ∑ d : Fin 4,
          M2 d c B' A' * firstPartial c (fun y => firstPartial d φ y) x)
      = ∑ c : Fin 4, ∑ d : Fin 4, (M2 c d B' A' + M2 d c B' A')
        * firstPartial c (fun y => firstPartial d φ y) x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    ring
  have hS'eq : (∑ c : Fin 4, ∑ d : Fin 4,
          M2 d c B' A' * firstPartial c (fun y => firstPartial d φ y) x)
      = ∑ c : Fin 4, ∑ d : Fin 4,
        M2 c d B' A' * firstPartial c (fun y => firstPartial d φ y) x :=
    hreindex.symm.trans hSS'
  have h2S : (∑ c : Fin 4, ∑ d : Fin 4,
          M2 c d B' A' * firstPartial c (fun y => firstPartial d φ y) x)
        + (∑ c : Fin 4, ∑ d : Fin 4,
          M2 c d B' A' * firstPartial c (fun y => firstPartial d φ y) x)
      = ∑ c : Fin 4, ∑ d : Fin 4, (M2 c d B' A' + M2 d c B' A')
        * firstPartial c (fun y => firstPartial d φ y) x := by
    have e := hadd
    rw [hS'eq] at e
    exact e
  have hmat : ∀ c d : Fin 4, (M2 c d B' A' + M2 d c B' A')
        * firstPartial c (fun y => firstPartial d φ y) x
      = ((if c = d then eta c else 0) * (if A' = B' then (1 : ℂ) else 0))
        * firstPartial c (fun y => firstPartial d φ y) x := by
    intro c d
    rw [M2_symm]
  have hdiag : ∀ c : Fin 4, firstPartial c (fun y => firstPartial c φ y) x
      = secondPartial c φ x :=
    fun c => firstPartial_diag φ c x
  have heval : (∑ c : Fin 4, ∑ d : Fin 4, (M2 c d B' A' + M2 d c B' A')
          * firstPartial c (fun y => firstPartial d φ y) x)
      = (if A' = B' then dalambertian φ x else 0) := by
    simp only [hmat]
    by_cases hAB : A' = B'
    · simp only [ite_eq_left hAB, mul_one, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, hdiag]
      exact sum_eta_secondPartial φ x
    · simp only [ite_eq_right hAB, mul_zero, zero_mul, Finset.sum_const_zero]
  have hfin : (∑ c : Fin 4, ∑ d : Fin 4,
          M2 c d B' A' * firstPartial c (fun y => firstPartial d φ y) x)
      = 2⁻¹ * ((∑ c : Fin 4, ∑ d : Fin 4,
          M2 c d B' A' * firstPartial c (fun y => firstPartial d φ y) x)
        + (∑ c : Fin 4, ∑ d : Fin 4,
          M2 c d B' A' * firstPartial c (fun y => firstPartial d φ y) x)) := by
    ring
  rw [hfin, h2S, heval]
  by_cases hAB : A' = B'
  · simp [hAB]
  · simp [hAB]

/-! ## D. The Klein–Gordon equation -/

/-- Let `μ > 0`. If two-component spinor fields satisfy the Dirac equations
`∇^{AA'} α_A = μ β^{A'}` and `∇_{AA'} β^{A'} = -μ α_A` in flat spacetime, then each
component satisfies the Klein–Gordon equation with mass `m = √2 μ`.

Minkowski space is `Fin 4 → ℝ` with coordinate `0` as time, of signature `(+, -, -, -)`.
`diracUp` is the spinor derivative contracting the unprimed index (`∇^{AA'}`) and `diracDown`
the one contracting the primed index (`∇_{AA'}`); both index spaces are `Fin 2`. They are the
normalized sigma-matrix contractions of the coordinate derivatives: the symbols are
`σₐ/√2` with `σ₀ = I` and `σ₁, σ₂, σ₃` the Pauli matrices, and index raising uses the
spinor metric, so that `∇_{AA'} ∇^{BA'} = ½ δ_A{}^B □` and
`∇^{AB'} ∇_{AA'} = ½ δ_{A'}{}^{B'} □`. The operators are plain functions on fields, with no
linearity claimed outside the `C^2` fields of the hypotheses. The Dirac equations then give
`(□ + 2μ²) α_A = 0` and `(□ + 2μ²) β^{A'} = 0`, hence with `m = √2 μ` both satisfy
`(□ + m²) φ = 0`.

Sources: R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 1*, Cambridge University
Press, 1984, Chapter 4. R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 2*,
Cambridge University Press, 1986. H. K. Dreiner, H. E. Haber and S. P. Martin, "Two-component
spinor techniques and Feynman rules for quantum field theory and supersymmetry", Physics
Reports 494 (2010), 1–196, Section 3.2, eq. (3.2.18), and Section 3.1. -/
public theorem two_spinor_dirac_klein_gordon
    (μ : ℝ) (hμ : 0 < μ)
    (α β : Fin 2 → (Fin 4 → ℝ) → ℂ)
    (hα : ∀ A, ContDiff ℝ 2 (α A))
    (hβ : ∀ A', ContDiff ℝ 2 (β A'))
    (hDirac1 : diracUp α = (μ : ℂ) • β)
    (hDirac2 : diracDown β = (-(μ : ℂ)) • α) :
    (∀ A, dalambertian (α A) + (2 * (μ : ℂ) ^ 2) • (α A) = 0) ∧
    (∀ A', dalambertian (β A') + (2 * (μ : ℂ) ^ 2) • (β A') = 0) ∧
    ∀ m : ℝ, m = Real.sqrt 2 * μ →
      (∀ A, dalambertian (α A) + (m : ℂ) ^ 2 • (α A) = 0) ∧
      (∀ A', dalambertian (β A') + (m : ℂ) ^ 2 • (β A') = 0) := by
  have _ := hμ
  have hKGα : ∀ B, dalambertian (α B) + (2 * (μ : ℂ) ^ 2) • (α B) = 0 := by
    intro B
    ext x
    have h1 : ∀ A' : Fin 2, diracUp α A' = (μ : ℂ) • β A' := fun A' => by
      have h := congrFun hDirac1 A'
      simpa [Pi.smul_apply] using h
    have hop : (∑ A' : Fin 2, nablaDown B A' (diracUp α A') x)
        = ∑ A' : Fin 2, nablaDown B A' ((μ : ℂ) • β A') x :=
      Finset.sum_congr rfl (fun A' _ => by rw [h1 A'])
    have hLHS : (∑ A' : Fin 2, nablaDown B A' (diracUp α A') x)
        = 2⁻¹ * dalambertian (α B) x := by
      have e1 : ∀ A' : Fin 2, nablaDown B A' (diracUp α A') x
          = ∑ A : Fin 2, nablaDown B A' (nablaUp A A' (α A)) x := by
        intro A'
        rw [diracUp_eq_sum α A']
        exact nablaDown_sum B A' _ _ x (fun A _ =>
          differentiableAt_nablaUp (α A) (hα A) A A' x)
      simp only [e1]
      rw [Finset.sum_comm]
      have e2 : ∀ A : Fin 2, (∑ A' : Fin 2, nablaDown B A' (nablaUp A A' (α A)) x)
          = (if A = B then 2⁻¹ * dalambertian (α A) x else 0) :=
        fun A => key1 (α A) (hα A) A B x
      simp only [e2, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hRHS : (∑ A' : Fin 2, nablaDown B A' ((μ : ℂ) • β A') x)
        = -((μ : ℂ) ^ 2) * (α B) x := by
      have e3 : ∀ A' : Fin 2, nablaDown B A' ((μ : ℂ) • β A') x
          = (μ : ℂ) * nablaDown B A' (β A') x := by
        intro A'
        exact nablaDown_smul B A' _ _ x ((hβ A').differentiable (by decide) x)
      simp only [e3, ← Finset.mul_sum]
      have e4 : (∑ A' : Fin 2, nablaDown B A' (β A') x) = diracDown β B x := by
        rw [diracDown_eq_sum β B]
        exact (Finset.sum_apply _ _ _).symm
      rw [e4]
      have e5 : diracDown β B x = (-(μ : ℂ)) * (α B) x := by
        have h := congrFun (congrFun hDirac2 B) x
        simpa [Pi.smul_apply, smul_eq_mul] using h
      rw [e5]
      ring
    rw [hLHS, hRHS] at hop
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    linear_combination 2 * hop
  have hKGβ : ∀ B', dalambertian (β B') + (2 * (μ : ℂ) ^ 2) • (β B') = 0 := by
    intro B'
    ext x
    have h2 : ∀ B : Fin 2, diracDown β B = (-(μ : ℂ)) • α B := fun B => by
      have h := congrFun hDirac2 B
      simpa [Pi.smul_apply] using h
    have hop : (∑ B : Fin 2, nablaUp B B' (diracDown β B) x)
        = ∑ B : Fin 2, nablaUp B B' ((-(μ : ℂ)) • α B) x :=
      Finset.sum_congr rfl (fun B _ => by rw [h2 B])
    have hLHS : (∑ B : Fin 2, nablaUp B B' (diracDown β B) x)
        = 2⁻¹ * dalambertian (β B') x := by
      have e1 : ∀ B : Fin 2, nablaUp B B' (diracDown β B) x
          = ∑ A' : Fin 2, nablaUp B B' (nablaDown B A' (β A')) x := by
        intro B
        rw [diracDown_eq_sum β B]
        exact nablaUp_sum B B' _ _ x (fun A' _ =>
          differentiableAt_nablaDown (β A') (hβ A') B A' x)
      simp only [e1]
      rw [Finset.sum_comm]
      have e2 : ∀ A' : Fin 2, (∑ B : Fin 2, nablaUp B B' (nablaDown B A' (β A')) x)
          = (if A' = B' then 2⁻¹ * dalambertian (β A') x else 0) :=
        fun A' => key2 (β A') (hβ A') A' B' x
      simp only [e2, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hRHS : (∑ B : Fin 2, nablaUp B B' ((-(μ : ℂ)) • α B) x)
        = -((μ : ℂ) ^ 2) * (β B') x := by
      have e3 : ∀ B : Fin 2, nablaUp B B' ((-(μ : ℂ)) • α B) x
          = (-(μ : ℂ)) * nablaUp B B' (α B) x := by
        intro B
        exact nablaUp_smul B B' _ _ x ((hα B).differentiable (by decide) x)
      simp only [e3, ← Finset.mul_sum]
      have e4 : (∑ B : Fin 2, nablaUp B B' (α B) x) = diracUp α B' x := by
        rw [diracUp_eq_sum α B']
        exact (Finset.sum_apply _ _ _).symm
      rw [e4]
      have e5 : diracUp α B' x = (μ : ℂ) * (β B') x := by
        have h := congrFun (congrFun hDirac1 B') x
        simpa [Pi.smul_apply, smul_eq_mul] using h
      rw [e5]
      ring
    rw [hLHS, hRHS] at hop
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    linear_combination 2 * hop
  refine ⟨hKGα, hKGβ, fun m hm => ?_⟩
  have hsqrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hm2 : ((m : ℝ) : ℂ) ^ 2 = 2 * (μ : ℂ) ^ 2 := by
    have e : ((m : ℝ) : ℂ) = (Real.sqrt 2 : ℂ) * (μ : ℂ) := by
      rw [hm]
      push_cast
      ring
    rw [e, mul_pow]
    have h2c : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast hsqrt
    rw [h2c]
  constructor
  · intro A
    rw [hm2]
    exact hKGα A
  · intro A'
    rw [hm2]
    exact hKGβ A'

end WantedExt.Physics
