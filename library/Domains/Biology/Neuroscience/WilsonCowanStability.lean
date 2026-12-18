/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import MathlibExt.Analysis.ODE.LinearizedSpectralStability
public import Domains.Biology.Neuroscience.WilsonCowanMoments

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Stability of uncorrelated Wilson–Cowan solutions

`WantedExt.Biology.WilsonCowanStabilityWanted.uncorrelated_stability` gives the
zero-correlation lift, the equilibrium spectrum and Floquet stability criteria in the
symmetric moment model. For cycles these include a repeated unit multiplier in the lift
and an invariant phase covariance.
-/

@[expose] public section

namespace WantedExt.Biology.WilsonCowanStabilityWanted

open scoped BigOperators ContDiff Matrix.Norms.Elementwise
open Polynomial

noncomputable section

/-- Embed a mean activity vector with identically zero correlations. -/
def uncorrelated (M : ℕ) (ν : Fin M → ℝ) : MomentIndex M → ℝ
  | .inl i => ν i
  | .inr _ => 0

/-- The neutral spectral criterion of Touboul and Ermentrout (2011) (proof of Theorem 1): no root
has positive real part and some root lies on the imaginary axis. It asserts no nonlinear or
boundedness conclusion. -/
def EquilibriumNeutral (p : ℂ[X]) : Prop :=
  (∀ z : ℂ, p.IsRoot z → z.re ≤ 0) ∧ ∃ z : ℂ, p.IsRoot z ∧ z.re = 0

/-- Exponential instability criterion for a monodromy matrix: some multiplier lies outside the
closed unit disk. -/
def CycleUnstable (p : ℂ[X]) : Prop :=
  ∃ z : ℂ, p.IsRoot z ∧ 1 < ‖z‖

/-- Neutral Floquet criterion: no multiplier outside the unit disk, and one on its boundary. -/
def CycleNeutral (p : ℂ[X]) : Prop :=
  (∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ 1) ∧ ∃ z : ℂ, p.IsRoot z ∧ ‖z‖ = 1

/-- Exponential orbital stability: a simple phase multiplier and strictly contracting others. -/
def CycleStable (p : ℂ[X]) : Prop :=
  ∃ q : ℂ[X], p = (X - C 1) * q ∧ ∀ z : ℂ, q.IsRoot z → ‖z‖ < 1

/-- Identity-initialized fundamental matrix for the specified linear variational equation. -/
def IsFundamental {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A Φ : ℝ → Matrix ι ι ℝ) : Prop :=
  Φ 0 = 1 ∧ IsIntegralCurve Φ (fun t Y => A t * Y)

open Matrix

private def orderedPair {M : ℕ} (i j : Fin M) : CorrelationIndex M :=
  ⟨(min i j, max i j), min_le_max⟩

private theorem orderedPair_val {M : ℕ} (p : CorrelationIndex M) :
    orderedPair p.val.1 p.val.2 = p :=
  Subtype.ext (Prod.ext (min_eq_left p.property) (max_eq_right p.property))

private def expandSymm {M : ℕ} {K : Type*} [CommSemiring K] :
    (CorrelationIndex M → K) →ₗ[K] Matrix (Fin M) (Fin M) K where
  toFun c := Matrix.of fun i j => c (orderedPair i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def readSymm {M : ℕ} {K : Type*} [CommSemiring K] :
    Matrix (Fin M) (Fin M) K →ₗ[K] (CorrelationIndex M → K) where
  toFun X p := X p.val.1 p.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem expandSymm_apply {M : ℕ} {K : Type*} [CommSemiring K]
    (c : CorrelationIndex M → K) (i j : Fin M) :
    expandSymm c i j = c (orderedPair i j) := rfl

private theorem read_expandSymm {M : ℕ} {K : Type*} [CommSemiring K]
    (c : CorrelationIndex M → K) : readSymm (expandSymm c) = c := by
  funext p
  change c (orderedPair p.val.1 p.val.2) = c p
  rw [orderedPair_val]

private theorem expandSymm_transpose {M : ℕ} {K : Type*} [CommSemiring K]
    (c : CorrelationIndex M → K) : (expandSymm c).transpose = expandSymm c := by
  ext i j
  simp only [transpose_apply, expandSymm_apply]
  congr 1
  exact Subtype.ext (Prod.ext (min_comm _ _) (max_comm _ _))

private theorem expand_readSymm {M : ℕ} {K : Type*} [CommSemiring K]
    {X : Matrix (Fin M) (Fin M) K} (h : X.transpose = X) : expandSymm (readSymm X) = X := by
  ext i j
  change X (min i j) (max i j) = X i j
  rcases le_total i j with hij | hji
  · rw [min_eq_left hij, max_eq_right hij]
  · rw [min_eq_right hji, max_eq_left hji]
    exact congrFun (congrFun h i) j

private theorem correlation_eq {M : ℕ} (x : MomentIndex M → ℝ) (i j : Fin M) :
    correlation M x i j = expandSymm (x ∘ Sum.inr) i j := by
  rw [expandSymm_apply]
  unfold correlation orderedPair
  split_ifs with h
  · simp [min_eq_left h, max_eq_right h]
  · have h' := le_of_lt (lt_of_not_ge h)
    simp [min_eq_right h', max_eq_left h']

private def congruence {M : ℕ} {K : Type*} [CommSemiring K] (A B : Matrix (Fin M) (Fin M) K) :
    Module.End K (Matrix (Fin M) (Fin M) K) :=
  (mulRightLinearMap (Fin M) K B.transpose).comp (mulLeftLinearMap (Fin M) K A)

private def lyapunov {M : ℕ} {K : Type*} [CommSemiring K] (A : Matrix (Fin M) (Fin M) K) :
    Module.End K (Matrix (Fin M) (Fin M) K) :=
  congruence A 1 + congruence 1 A

private theorem congruence_apply {M : ℕ} {K : Type*} [CommSemiring K]
    (A B X : Matrix (Fin M) (Fin M) K) : congruence A B X = A * X * B.transpose := rfl

private theorem lyapunov_apply {M : ℕ} {K : Type*} [CommSemiring K]
    (A X : Matrix (Fin M) (Fin M) K) : lyapunov A X = A * X + X * A.transpose := by
  simp [lyapunov, congruence_apply]

private def onSymm {M : ℕ} {K : Type*} [CommSemiring K]
    (L : Module.End K (Matrix (Fin M) (Fin M) K)) :
    Matrix (CorrelationIndex M) (CorrelationIndex M) K :=
  LinearMap.toMatrix' (readSymm.comp (L.comp expandSymm))

private theorem onSymm_mulVec {M : ℕ} {K : Type*} [CommSemiring K]
    (L : Module.End K (Matrix (Fin M) (Fin M) K)) (c : CorrelationIndex M → K) :
    onSymm L *ᵥ c = readSymm (L (expandSymm c)) :=
  LinearMap.toMatrix'_mulVec _ _

private theorem onSymm_apply {M : ℕ} {K : Type*} [CommSemiring K]
    (L : Module.End K (Matrix (Fin M) (Fin M) K)) (p q : CorrelationIndex M) :
    onSymm L p q = L (expandSymm (Pi.single q 1)) p.val.1 p.val.2 :=
  LinearMap.toMatrix'_apply _ _ _

private theorem jacobian_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → ℝ) → (ι → ℝ)) (x y : ι → ℝ) :
    jacobian F x *ᵥ y = fderiv ℝ F x y :=
  LinearMap.toMatrix'_mulVec _ _

private theorem hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) : HasDerivAt (fun t : ℝ => x + t • y) y 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add x

private theorem hasDerivAt_matrix_mul {M : ℕ}
    {A B : ℝ → Matrix (Fin M) (Fin M) ℝ}
    {A' B' : Matrix (Fin M) (Fin M) ℝ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s => A s * B s) (A' * B t + A t * B') t := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    ((hasDerivAt_pi.mp (hasDerivAt_pi.mp hA i) k).mul
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hB k) j))

private theorem hasDerivAt_transpose {M : ℕ}
    {A : ℝ → Matrix (Fin M) (Fin M) ℝ} {A' : Matrix (Fin M) (Fin M) ℝ} {t : ℝ}
    (hA : HasDerivAt A A' t) : HasDerivAt (fun s => (A s).transpose) A'.transpose t :=
  hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hA j) i

private theorem fromBlocks_of_actions {M : ℕ} {A : Matrix (Fin M) (Fin M) ℝ}
    {J : Matrix (MomentIndex M) (MomentIndex M) ℝ}
    {C : Matrix (CorrelationIndex M) (CorrelationIndex M) ℝ}
    (hleft : ∀ z, J *ᵥ uncorrelated M z = uncorrelated M (A *ᵥ z))
    (hright : ∀ y, (J *ᵥ y) ∘ Sum.inr = C *ᵥ (y ∘ Sum.inr)) :
    ∃ B, J = fromBlocks A B 0 C := by
  refine ⟨Matrix.of fun i j => J (.inl i) (.inr j), ?_⟩
  ext p q : 1
  cases q with
  | inl j =>
    have he : uncorrelated M (Pi.single j 1) = Pi.single (.inl j) 1 := by
      funext k
      cases k <;> simp [uncorrelated, Pi.single_apply]
    have h := hleft (Pi.single j 1)
    rw [he, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h
    cases p <;> exact congrFun h _
  | inr j =>
    cases p with
    | inl i => rfl
    | inr i =>
      have he : (Pi.single (.inr j) (1 : ℝ) : MomentIndex M → ℝ) ∘ Sum.inr = Pi.single j 1 := by
        funext k
        simp [Pi.single_apply]
      have h := hright (Pi.single (.inr j) 1)
      rw [he, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h
      exact congrFun h i

section Fields

variable {M : ℕ} (w : Matrix (Fin M) (Fin M) ℝ) (α I : Fin M → ℝ)
  (f : Fin M → ℝ → ℝ) (hf : ∀ i, ContDiff ℝ ∞ (f i))

include hf

private theorem wc_smooth : ContDiff ℝ ∞ (wcField M w α I f) := by
  apply contDiff_pi.mpr
  intro i
  unfold wcField input
  fun_prop

private theorem moment_smooth : ContDiff ℝ ∞ (momentField M w α I f) := by
  have hd (i : Fin M) : ContDiff ℝ ∞ (deriv (f i)) := (contDiff_infty_iff_deriv.mp (hf i)).2
  have hdd (i : Fin M) : ContDiff ℝ ∞ (deriv (deriv (f i))) :=
    (contDiff_infty_iff_deriv.mp (hd i)).2
  have hwc := wc_smooth w α I f hf
  have hc (i j : Fin M) : ContDiff ℝ ∞ (fun x => correlation M x i j) := by
    simp only [correlation_eq, expandSymm_apply, Function.comp_apply]
    fun_prop
  have hs (i : Fin M) :
      ContDiff ℝ ∞ (fun x : MomentIndex M → ℝ => input M w I (x ∘ Sum.inl) i) := by
    unfold input
    simp only [Function.comp_apply]
    fun_prop
  have hm : ContDiff ℝ ∞ (fun x : MomentIndex M → ℝ => x ∘ (Sum.inl : Fin M → MomentIndex M)) := by
    apply contDiff_pi.mpr
    intro i
    exact contDiff_apply ℝ (fun _ : MomentIndex M => ℝ) (.inl i)
  apply contDiff_pi.mpr
  intro p
  cases p with
  | inl i =>
    have h := contDiff_pi.mp (hwc.comp hm) i
    change ContDiff ℝ ∞ (fun x => wcField M w α I f (x ∘ Sum.inl) i + _)
    fun_prop
  | inr p =>
    change ContDiff ℝ ∞ (fun x => -(α p.val.1 + α p.val.2) * correlation M x p.val.1 p.val.2 + _)
    fun_prop

private theorem wc_entries (ν : Fin M → ℝ) (i j : Fin M) :
    jacobian (wcField M w α I f) ν i j =
      (if i = j then -α i else 0) + deriv (f i) (input M w I ν i) * w i j := by
  let y : Fin M → ℝ := Pi.single j 1
  have hν (k : Fin M) : HasDerivAt (fun t : ℝ => (ν + t • y) k) (y k) 0 :=
    hasDerivAt_pi.mp (hasDerivAt_line ν y) k
  have hinput : HasDerivAt (fun t : ℝ => input M w I (ν + t • y) i) (w i j) 0 := by
    simpa [input, y, Pi.single_apply] using
      (HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => (hν k).const_mul (w i k))).add_const (I i)
  have hgain := ((hf i).differentiable (by simp) (input M w I ν i)).hasDerivAt
  have hg := hgain.comp_of_eq 0 hinput (by simp)
  have hh := ((hν i).const_mul (-α i)).add hg
  have hj := ((wc_smooth w α I f hf).differentiable (by simp) ν).hasFDerivAt
  have hl := hj.comp_hasDerivAt_of_eq 0 (hasDerivAt_line ν y) (by simp)
  have he := (hasDerivAt_pi.mp hl i).unique hh
  simpa [jacobian, LinearMap.toMatrix'_apply, y, Pi.single_apply] using he

private theorem correlation_field (x : MomentIndex M → ℝ) (p : CorrelationIndex M) :
    momentField M w α I f x (.inr p) =
      lyapunov (jacobian (wcField M w α I f) (x ∘ Sum.inl)) (Matrix.of (correlation M x))
        p.val.1 p.val.2 := by
  have hc (i j : Fin M) : correlation M x i j = correlation M x j i := by
    rw [correlation_eq, correlation_eq]
    exact (congrFun (congrFun (expandSymm_transpose (x ∘ Sum.inr)) i) j).symm
  simp only [momentField, lyapunov_apply, Matrix.add_apply, Matrix.mul_apply, transpose_apply,
    wc_entries w α I f hf, Matrix.of_apply, add_mul, mul_add, Finset.sum_add_distrib]
  simp only [ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  have hs : ∑ k, correlation M x p.val.1 k *
        (deriv (f p.val.2) (input M w I (x ∘ Sum.inl) p.val.2) * w p.val.2 k) =
      ∑ k, deriv (f p.val.2) (input M w I (x ∘ Sum.inl) p.val.2) * w p.val.2 k *
        correlation M x k p.val.1 := by
    apply Finset.sum_congr rfl
    intro k _
    rw [hc p.val.1 k, mul_comm]
  rw [hs]
  ring

omit hf in
private theorem field_embed (ν : Fin M → ℝ) :
    momentField M w α I f (uncorrelated M ν) = uncorrelated M (wcField M w α I f ν) := by
  have hc (i j : Fin M) : correlation M (uncorrelated M ν) i j = 0 := by
    rw [correlation_eq, expandSymm_apply]
    rfl
  funext p
  cases p <;> simp [momentField, uncorrelated, hc, Function.comp_def]

omit hf in
private theorem lift_curve {U : Set ℝ} {ν : ℝ → Fin M → ℝ}
    (hν : IsIntegralCurveOn ν (fun _ => wcField M w α I f) U) :
    IsIntegralCurveOn (fun s => uncorrelated M (ν s)) (fun _ => momentField M w α I f) U := by
  intro t ht
  change HasDerivWithinAt _ (momentField M w α I f (uncorrelated M (ν t))) U t
  rw [field_embed]
  apply hasDerivWithinAt_pi.mpr
  intro p
  cases p with
  | inl i => exact hasDerivWithinAt_pi.mp (hν t ht) i
  | inr p => exact hasDerivWithinAt_const _ _ _

private theorem wc_jacobian_smooth :
    ContDiff ℝ ∞ (jacobian (wcField M w α I f)) := by
  have hd (i : Fin M) : ContDiff ℝ ∞ (deriv (f i)) := (contDiff_infty_iff_deriv.mp (hf i)).2
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp only [wc_entries w α I f hf, input]
  fun_prop

private theorem moment_jacobian_corr (ν : Fin M → ℝ) (y : MomentIndex M → ℝ) :
    (jacobian (momentField M w α I f) (uncorrelated M ν) *ᵥ y) ∘ Sum.inr =
      onSymm (lyapunov (jacobian (wcField M w α I f) ν)) *ᵥ (y ∘ Sum.inr) := by
  let x := uncorrelated M ν
  let A := fun t : ℝ => jacobian (wcField M w α I f) ((x + t • y) ∘ Sum.inl)
  let D := fun t : ℝ => expandSymm ((x + t • y) ∘ Sum.inr)
  have hmean : ContDiff ℝ ∞ (fun t : ℝ => (x + t • y) ∘ (Sum.inl : Fin M → MomentIndex M)) := by
    apply contDiff_pi.mpr
    intro i
    change ContDiff ℝ ∞ (fun t : ℝ => x (.inl i) + t * y (.inl i))
    fun_prop
  have hA : DifferentiableAt ℝ A 0 :=
    ((wc_jacobian_smooth w α I f hf).comp hmean).differentiable (by simp) 0
  have hD : HasDerivAt D (expandSymm (y ∘ Sum.inr)) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    exact hasDerivAt_pi.mp (hasDerivAt_line x y) (.inr (orderedPair i j))
  have hD0 : D 0 = 0 := by
    ext i j
    simp [D, x, expandSymm_apply, uncorrelated]
  have hA0 : A 0 = jacobian (wcField M w α I f) ν := by
    simp [A, x, uncorrelated, Function.comp_def]
  have hprod := (hasDerivAt_matrix_mul hA.hasDerivAt hD).add
    (hasDerivAt_matrix_mul hD (hasDerivAt_transpose hA.hasDerivAt))
  simp only [hD0, hA0, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero] at hprod
  have hG := ((moment_smooth w α I f hf).differentiable (by simp) x).hasFDerivAt
  have hline := hG.comp_hasDerivAt_of_eq 0 (hasDerivAt_line x y) (by simp)
  funext p
  rw [onSymm_mulVec, Function.comp_apply, jacobian_mulVec]
  apply (hasDerivAt_pi.mp hline (.inr p)).unique
  convert hasDerivAt_pi.mp (hasDerivAt_pi.mp hprod p.val.1) p.val.2 using 1
  · funext t
    rw [Function.comp_apply, correlation_field w α I f hf, lyapunov_apply]
    have h : Matrix.of (correlation M (x + t • y)) = D t := by
      ext i j
      exact correlation_eq _ _ _
    rw [h]
    rfl
  · change lyapunov _ _ _ _ = _
    rw [lyapunov_apply]

private theorem moment_jacobian_mean (ν z : Fin M → ℝ) :
    jacobian (momentField M w α I f) (uncorrelated M ν) *ᵥ uncorrelated M z =
      uncorrelated M (jacobian (wcField M w α I f) ν *ᵥ z) := by
  rw [jacobian_mulVec, jacobian_mulVec]
  let x := uncorrelated M ν
  have hG := ((moment_smooth w α I f hf).differentiable (by simp) x).hasFDerivAt
  have hF := ((wc_smooth w α I f hf).differentiable (by simp) ν).hasFDerivAt
  have hG' := hG.comp_hasDerivAt_of_eq 0 (hasDerivAt_line x (uncorrelated M z)) (by simp)
  have hF' := hF.comp_hasDerivAt_of_eq 0 (hasDerivAt_line ν z) (by simp)
  have heq (t : ℝ) : x + t • uncorrelated M z = uncorrelated M (ν + t • z) := by
    funext p
    cases p <;> simp [x, uncorrelated]
  have hcomp :
      momentField M w α I f ∘ (fun t : ℝ => x + t • uncorrelated M z) =
        fun t : ℝ => uncorrelated M (wcField M w α I f (ν + t • z)) := by
    funext t
    exact (congrArg (momentField M w α I f) (heq t)).trans (field_embed w α I f _)
  rw [hcomp] at hG'
  apply hG'.unique
  apply hasDerivAt_pi.mpr
  intro p
  cases p with
  | inl i => exact hasDerivAt_pi.mp hF' i
  | inr p => exact hasDerivAt_const _ _

end Fields

section SymmetricSpectrum

/-- Order symmetric coordinates by the sum of their indices, breaking ties by the first index. -/
private def correlationRank {M : ℕ} (p : CorrelationIndex M) : ℕ ×ₗ ℕ :=
  toLex (p.val.1.val + p.val.2.val, p.val.1.val)

private theorem correlationRank_injective {M : ℕ} :
    Function.Injective (correlationRank (M := M)) := by
  intro p q h
  have hh := toLex.injective h
  have hs := congrArg Prod.fst hh
  have hi := congrArg Prod.snd hh
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext
  · exact hi
  · change p.val.2.val = q.val.2.val
    change p.val.1.val + p.val.2.val = q.val.1.val + q.val.2.val at hs
    change p.val.1.val = q.val.1.val at hi
    omega

private theorem orderedPair_sum {M : ℕ} (i j : Fin M) :
    (orderedPair i j).val.1.val + (orderedPair i j).val.2.val = i.val + j.val := by
  rcases le_total i j with hij | hji
  · simp [orderedPair, min_eq_left hij, max_eq_right hij]
  · simp [orderedPair, min_eq_right hji, max_eq_left hji, add_comm]

variable {M : ℕ} {K : Type*} [CommRing K]

private theorem congruence_sum (A B X : Matrix (Fin M) (Fin M) K) (i j : Fin M) :
    congruence A B X i j = ∑ l, ∑ k, A i k * X k l * B j l := by
  simp only [congruence_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]

private theorem congruence_term_eq_zero (A B : Matrix (Fin M) (Fin M) K)
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) (p q : CorrelationIndex M)
    (k l : Fin M) (h : q.val.1.val + q.val.2.val ≤ p.val.1.val + p.val.2.val)
    (hne : k ≠ p.val.1 ∨ l ≠ p.val.2) :
    A p.val.1 k * expandSymm (Pi.single q 1) k l * B p.val.2 l = 0 := by
  by_cases hk : k < p.val.1
  · rw [hA hk, zero_mul, zero_mul]
  by_cases hl : l < p.val.2
  · rw [hB hl, mul_zero]
  have hs : p.val.1.val + p.val.2.val < k.val + l.val := by
    change ¬ k.val < p.val.1.val at hk
    change ¬ l.val < p.val.2.val at hl
    rcases hne with hn | hn
    · have hh : k.val ≠ p.val.1.val := fun e => hn (Fin.ext e)
      omega
    · have hh : l.val ≠ p.val.2.val := fun e => hn (Fin.ext e)
      omega
  have hq : orderedPair k l ≠ q := by
    intro e
    have hh := orderedPair_sum k l
    rw [e] at hh
    omega
  simp [expandSymm_apply, hq]

private theorem congruence_triangular (A B : Matrix (Fin M) (Fin M) K)
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) {p q : CorrelationIndex M}
    (h : correlationRank q < correlationRank p) :
    onSymm (congruence A B) p q = 0 := by
  have hne : p ≠ q := by
    intro e
    subst q
    exact (lt_irrefl _) h
  have hsum : q.val.1.val + q.val.2.val ≤ p.val.1.val + p.val.2.val := by
    rcases Prod.Lex.toLex_lt_toLex.mp h with hs | ⟨hs, _⟩
    · exact hs.le
    · exact hs.le
  rw [onSymm_apply, congruence_sum]
  apply Finset.sum_eq_zero
  intro l _
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k = p.val.1
  · by_cases hl : l = p.val.2
    · subst k l
      simp [expandSymm_apply, orderedPair_val, hne]
    · exact congruence_term_eq_zero A B hA hB p q k l hsum (.inr hl)
  · exact congruence_term_eq_zero A B hA hB p q k l hsum (.inl hk)

private theorem congruence_diag (A B : Matrix (Fin M) (Fin M) K)
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) (p : CorrelationIndex M) :
    onSymm (congruence A B) p p = A p.val.1 p.val.1 * B p.val.2 p.val.2 := by
  classical
  rw [onSymm_apply, congruence_sum, Finset.sum_eq_single_of_mem p.val.2 (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem p.val.1 (Finset.mem_univ _)]
    · simp [expandSymm_apply, orderedPair_val]
    · intro k _ hk
      exact congruence_term_eq_zero A B hA hB p p k p.val.2 le_rfl (.inl hk)
  · intro l _ hl
    exact Finset.sum_eq_zero fun k _ =>
      congruence_term_eq_zero A B hA hB p p k l le_rfl (.inr hl)

private theorem congruence_symmetric (A X : Matrix (Fin M) (Fin M) K) (hX : X.transpose = X) :
    (congruence A A X).transpose = congruence A A X := by
  simp [congruence_apply, Matrix.transpose_mul, hX, Matrix.mul_assoc]

private theorem lyapunov_symmetric (A X : Matrix (Fin M) (Fin M) K) (hX : X.transpose = X) :
    (lyapunov A X).transpose = lyapunov A X := by
  simp [lyapunov_apply, Matrix.transpose_mul, hX, add_comm]

private theorem onSymm_comp (L N : Module.End K (Matrix (Fin M) (Fin M) K))
    (hN : ∀ X, X.transpose = X → (N X).transpose = N X) :
    onSymm (L.comp N) = onSymm L * onSymm N := by
  apply Matrix.mulVec_injective
  funext c
  rw [← Matrix.mulVec_mulVec, onSymm_mulVec, onSymm_mulVec, onSymm_mulVec]
  rw [expand_readSymm (hN _ (expandSymm_transpose c))]
  rfl

private theorem onSymm_id :
    onSymm (LinearMap.id : Module.End K (Matrix (Fin M) (Fin M) K)) = 1 := by
  apply Matrix.mulVec_injective
  funext c
  rw [onSymm_mulVec, Matrix.one_mulVec, LinearMap.id_apply, read_expandSymm]

private theorem onSymm_add (L N : Module.End K (Matrix (Fin M) (Fin M) K)) :
    onSymm (L + N) = onSymm L + onSymm N := by
  ext p q : 1
  simp only [onSymm_apply, LinearMap.add_apply, Matrix.add_apply]

private theorem symmetric_charpoly_congr
    (L N : Module.End K (Matrix (Fin M) (Fin M) K)) (P Q : Matrix (Fin M) (Fin M) K)
    (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hN : ∀ X, X.transpose = X → (N X).transpose = N X)
    (h : ∀ X, L (congruence P P X) = congruence P P (N X)) :
    (onSymm L).charpoly = (onSymm N).charpoly := by
  have he : L.comp (congruence P P) = (congruence P P).comp N := LinearMap.ext h
  have hc : onSymm L * onSymm (congruence P P) =
      onSymm (congruence P P) * onSymm N := by
    rw [← onSymm_comp _ _ (congruence_symmetric P), he, onSymm_comp _ _ hN]
  have hinv (U V : Matrix (Fin M) (Fin M) K) (hUV : U * V = 1) :
      onSymm (congruence U U) * onSymm (congruence V V) = 1 := by
    rw [← onSymm_comp _ _ (congruence_symmetric V), ← onSymm_id]
    congr 1
    ext X : 1
    change congruence U U (congruence V V X) = X
    simp only [congruence_apply]
    calc
      U * (V * X * V.transpose) * U.transpose =
          (U * V) * X * (V.transpose * U.transpose) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [← Matrix.transpose_mul, hUV, Matrix.transpose_one, Matrix.one_mul,
          Matrix.mul_one]
  have hL : onSymm L = onSymm (congruence P P) * onSymm N * onSymm (congruence Q Q) := by
    rw [← hc, Matrix.mul_assoc, hinv P Q hPQ, Matrix.mul_one]
  rw [hL, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hinv Q P hQP, Matrix.one_mul]

-- Extend an eigenline by lifting a triangularizing basis of its quotient.
private theorem triangular_basis {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {n : ℕ} (hn : Module.finrank ℂ V = n) (L : Module.End ℂ V) :
    ∃ b : Module.Basis (Fin n) ℂ V, (LinearMap.toMatrix b b L).IsUpperTriangular := by
  induction n generalizing V with
  | zero =>
    refine ⟨Module.finBasisOfFinrankEq ℂ V hn, ?_⟩
    intro i
    exact Fin.elim0 i
  | succ n ih =>
    have hrank : 0 < Module.finrank ℂ V := by rw [hn]; exact Nat.succ_pos _
    let : Nontrivial V := Module.finrank_pos_iff.mp hrank
    obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue L
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp ha
    let W : Submodule ℂ V := ℂ ∙ v
    have hW : W ≤ W.comap L := by
      rw [Submodule.span_singleton_le_iff_mem]
      change L v ∈ W
      rw [Module.End.mem_eigenspace_iff.mp hv]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
    have hdim : Module.finrank ℂ W = 1 := finrank_span_singleton hv0
    have hquot : Module.finrank ℂ (V ⧸ W) = n := by
      have := W.finrank_quotient_add_finrank
      omega
    obtain ⟨bQ, hbQ⟩ := ih hquot (W.mapQ W L hW)
    let bW := Module.finBasisOfFinrankEq ℂ W hdim
    let e : (Fin 1 ⊕ Fin n) ≃ Fin (n + 1) :=
      finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))
    refine ⟨(bW.sumQuot bQ).reindex e, ?_⟩
    intro i j hij
    obtain ⟨i | i, rfl⟩ := e.surjective i <;> obtain ⟨j | j, rfl⟩ := e.surjective j
    · exact (lt_irrefl _ (Subsingleton.elim j i ▸ hij)).elim
    · change 1 + j.val < i.val at hij
      omega
    · simp only [LinearMap.toMatrix_apply, Module.Basis.reindex_apply,
        Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, Module.Basis.sumQuot_inl]
      exact bW.sumQuot_repr_inr_of_mem bQ _ (hW (bW j).property) i
    · change 1 + j.val < 1 + i.val at hij
      have hij' : j < i := by omega
      simp only [LinearMap.toMatrix_apply, Module.Basis.reindex_apply,
        Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, Module.Basis.sumQuot_repr_inr,
        Submodule.mkQ_apply]
      rw [← Submodule.mapQ_apply W W L (h := hW), Module.Basis.sumQuot_inr]
      simpa only [LinearMap.toMatrix_apply] using hbQ hij'

private theorem triangular_similarity (A : Matrix (Fin M) (Fin M) ℂ) :
    ∃ P Q U : Matrix (Fin M) (Fin M) ℂ, P * Q = 1 ∧ Q * P = 1 ∧
      U.IsUpperTriangular ∧ A = P * U * Q := by
  let e := Pi.basisFun ℂ (Fin M)
  let L := Matrix.toLin e e A
  obtain ⟨b, hb⟩ := triangular_basis (V := Fin M → ℂ) (n := M) (by simp) L
  refine ⟨e.toMatrix b, b.toMatrix e, LinearMap.toMatrix b b L,
    Module.Basis.toMatrix_mul_toMatrix_flip e b, Module.Basis.toMatrix_mul_toMatrix_flip b e,
    hb, ?_⟩
  rw [basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
  exact (LinearMap.toMatrix_toLin e e A).symm

private theorem symmetric_charpolys (A : Matrix (Fin M) (Fin M) ℂ) :
    ∃ lam : Fin M → ℂ,
      A.charpoly = ∏ i, (X - C (lam i)) ∧
      (onSymm (lyapunov A)).charpoly =
        ∏ p : CorrelationIndex M, (X - C (lam p.val.1 + lam p.val.2)) ∧
      (onSymm (congruence A A)).charpoly =
        ∏ p : CorrelationIndex M, (X - C (lam p.val.1 * lam p.val.2)) := by
  obtain ⟨P, Q, U, hright, hleft, hU, hA⟩ := triangular_similarity A
  have hAP : A * P = P * U := by
    rw [hA, Matrix.mul_assoc _ Q P, hleft, Matrix.mul_one]
  have hAt : P.transpose * A.transpose = U.transpose * P.transpose := by
    rw [← Matrix.transpose_mul, hAP, Matrix.transpose_mul]
  have hc : (onSymm (congruence A A)).charpoly = (onSymm (congruence U U)).charpoly := by
    apply symmetric_charpoly_congr _ _ P Q hright hleft (congruence_symmetric U)
    intro X
    simp only [congruence_apply]
    calc
      A * (P * X * P.transpose) * A.transpose =
          (A * P) * X * (P.transpose * A.transpose) := by simp only [Matrix.mul_assoc]
      _ = P * (U * X * U.transpose) * P.transpose := by
        rw [hAP, hAt]
        simp only [Matrix.mul_assoc]
  have hl : (onSymm (lyapunov A)).charpoly = (onSymm (lyapunov U)).charpoly := by
    apply symmetric_charpoly_congr _ _ P Q hright hleft (lyapunov_symmetric U)
    intro X
    simp only [congruence_apply, lyapunov_apply, Matrix.mul_add, Matrix.add_mul]
    congr 1
    · rw [← Matrix.mul_assoc A (P * X) P.transpose, ← Matrix.mul_assoc A P X, hAP]
      simp only [Matrix.mul_assoc]
    · rw [Matrix.mul_assoc (P * X) P.transpose A.transpose, hAt]
      simp only [Matrix.mul_assoc]
  let order : LinearOrder (CorrelationIndex M) :=
    LinearOrder.lift' correlationRank correlationRank_injective
  have htri (B D : Matrix (Fin M) (Fin M) ℂ) (hB : B.IsUpperTriangular)
      (hD : D.IsUpperTriangular) :
      @Matrix.IsUpperTriangular _ ℂ _ order.toLT (onSymm (congruence B D)) :=
    fun _ _ h => congruence_triangular B D hB hD h
  have h1 : (1 : Matrix (Fin M) (Fin M) ℂ).IsUpperTriangular :=
    fun _ _ h => Matrix.one_apply_ne h.ne'
  refine ⟨fun i => U i i, ?_, ?_, ?_⟩
  · rw [hA, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hleft, Matrix.one_mul,
      Matrix.charpoly_of_isUpperTriangular _ hU]
  · rw [hl, lyapunov, onSymm_add, @Matrix.charpoly_of_isUpperTriangular ℂ _ _ _ _ order _
      (fun i j h => by rw [Matrix.add_apply, htri U 1 hU h1 h, htri 1 U h1 hU h, add_zero])]
    simp only [Matrix.add_apply, congruence_diag U 1 hU h1, congruence_diag 1 U h1 hU,
      Matrix.one_apply_eq, mul_one, one_mul]
  · rw [hc, @Matrix.charpoly_of_isUpperTriangular ℂ _ _ _ _ order _ (htri U U hU hU)]
    simp only [congruence_diag U U hU hU]

end SymmetricSpectrum

section RootCriteria

variable {M : ℕ}

private theorem map_expand_single (q : CorrelationIndex M) :
    (expandSymm (Pi.single q (1 : ℝ))).map Complex.ofReal =
      expandSymm (Pi.single q (1 : ℂ)) := by
  ext i j : 1
  simp only [Matrix.map_apply, expandSymm_apply, Pi.single_apply]
  split <;> simp

private theorem map_congruence (A B D : Matrix (Fin M) (Fin M) ℝ) :
    (congruence A B D).map Complex.ofReal =
      congruence (A.map Complex.ofReal) (B.map Complex.ofReal) (D.map Complex.ofReal) := by
  let g := Complex.ofRealHom.mapMatrix (m := Fin M)
  change g (A * D * B.transpose) = g A * g D * g B.transpose
  rw [map_mul, map_mul]

private theorem map_lyapunov (A D : Matrix (Fin M) (Fin M) ℝ) :
    (lyapunov A D).map Complex.ofReal = lyapunov (A.map Complex.ofReal) (D.map Complex.ofReal) := by
  simp only [lyapunov_apply]
  let g := Complex.ofRealHom.mapMatrix (m := Fin M)
  change g (A * D + D * A.transpose) = g A * g D + g D * g A.transpose
  rw [map_add, map_mul, map_mul]

private theorem characteristic_lyapunov (A : Matrix (Fin M) (Fin M) ℝ) :
    characteristic (onSymm (lyapunov A)) = (onSymm (lyapunov (A.map Complex.ofReal))).charpoly := by
  apply congrArg Matrix.charpoly
  ext p q : 1
  simp only [Matrix.map_apply, onSymm_apply]
  have h := map_lyapunov A (expandSymm (Pi.single q (1 : ℝ)))
  rw [map_expand_single] at h
  exact congrFun (congrFun h p.val.1) p.val.2

private theorem characteristic_congruence (A : Matrix (Fin M) (Fin M) ℝ) :
    characteristic (onSymm (congruence A A)) =
      (onSymm (congruence (A.map Complex.ofReal) (A.map Complex.ofReal))).charpoly := by
  apply congrArg Matrix.charpoly
  ext p q : 1
  simp only [Matrix.map_apply, onSymm_apply]
  have h := map_congruence A A (expandSymm (Pi.single q (1 : ℝ)))
  rw [map_expand_single] at h
  exact congrFun (congrFun h p.val.1) p.val.2

private theorem characteristic_fromBlocks {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (D : Matrix κ κ ℝ) :
    characteristic (fromBlocks A B 0 D) = characteristic A * characteristic D := by
  have h : (fromBlocks A B (0 : Matrix κ ι ℝ) D).map Complex.ofReal =
      fromBlocks (A.map Complex.ofReal) (B.map Complex.ofReal) 0 (D.map Complex.ofReal) := by
    ext i j : 1
    cases i <;> cases j <;> simp
  simp only [characteristic, h, Matrix.charpoly_fromBlocks_zero₂₁]

private theorem roots_of_factors {ι : Type*} [Fintype ι] (lam : ι → ℂ) (z : ℂ) :
    (∏ i, (X - C (lam i))).IsRoot z ↔ ∃ i, z = lam i := by
  rw [Polynomial.isRoot_prod]
  simp [Polynomial.IsRoot, sub_eq_zero]

private theorem roots_of_blocks (lam : Fin M → ℂ) (combine : ℂ → ℂ → ℂ)
    {p q : ℂ[X]}
    (hq : q = p * ∏ ij : CorrelationIndex M, (X - C (combine (lam ij.val.1) (lam ij.val.2))))
    (z : ℂ) :
    q.IsRoot z ↔ p.IsRoot z ∨
      ∃ ij : CorrelationIndex M, z = combine (lam ij.val.1) (lam ij.val.2) := by
  rw [hq, Polynomial.IsRoot.def, Polynomial.eval_mul, mul_eq_zero]
  change p.IsRoot z ∨ (∏ ij : CorrelationIndex M,
     (X - C (combine (lam ij.val.1) (lam ij.val.2)))).IsRoot z ↔ _
  rw [roots_of_factors]

private theorem equilibrium_criteria {p q : ℂ[X]} (lam : Fin M → ℂ)
    (hp : p = ∏ i, (X - C (lam i)))
    (hq : q = p * ∏ ij : CorrelationIndex M, (X - C (lam ij.val.1 + lam ij.val.2))) :
    (EquilibriumStable q ↔ EquilibriumStable p) ∧
    (EquilibriumUnstable q ↔ EquilibriumUnstable p) ∧
    (EquilibriumNeutral q ↔ EquilibriumNeutral p) := by
  have hroots := roots_of_blocks lam (· + ·) hq
  have hroot (i : Fin M) : p.IsRoot (lam i) := by rw [hp, roots_of_factors]; exact ⟨i, rfl⟩
  have hin {z : ℂ} (hz : p.IsRoot z) : q.IsRoot z := (hroots z).mpr (.inl hz)
  have hbound (h : ∀ z, p.IsRoot z → z.re ≤ 0) (z : ℂ) (hz : q.IsRoot z) : z.re ≤ 0 := by
    rcases (hroots z).mp hz with hz | ⟨ij, rfl⟩
    · exact h z hz
    · rw [Complex.add_re]
      exact add_nonpos (h _ (hroot _)) (h _ (hroot _))
  refine ⟨⟨fun h _ hz => h _ (hin hz), ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h z hz
    rcases (hroots z).mp hz with hz | ⟨ij, rfl⟩
    · exact h z hz
    · rw [Complex.add_re]
      exact add_neg (h _ (hroot _)) (h _ (hroot _))
  · intro h
    by_contra h'
    obtain ⟨z, hz, hzpos⟩ := h
    exact (not_lt_of_ge (hbound (fun a ha => le_of_not_gt fun hgt => h' ⟨a, ha, hgt⟩) z hz))
      hzpos
  · rintro ⟨z, hz, hr⟩
    exact ⟨z, hin hz, hr⟩
  · rintro ⟨h, z, hz, hr⟩
    have hpbound : ∀ z, p.IsRoot z → z.re ≤ 0 := fun z hz => h z (hin hz)
    refine ⟨hpbound, ?_⟩
    rcases (hroots z).mp hz with hz | ⟨ij, rfl⟩
    · exact ⟨z, hz, hr⟩
    · rw [Complex.add_re] at hr
      have hi := hpbound _ (hroot ij.val.1)
      have hj := hpbound _ (hroot ij.val.2)
      exact ⟨lam ij.val.1, hroot _, by linarith⟩
  · rintro ⟨h, z, hz, hr⟩
    exact ⟨hbound h, z, hin hz, hr⟩

private theorem cycle_criteria {p q : ℂ[X]} (lam : Fin M → ℂ)
    (hp : p = ∏ i, (X - C (lam i)))
    (hq : q = p * ∏ ij : CorrelationIndex M, (X - C (lam ij.val.1 * lam ij.val.2)))
    (hphase : p.IsRoot 1) :
    (CycleUnstable q ↔ CycleUnstable p) ∧ (CycleStable p → CycleNeutral q) ∧
    (CycleNeutral p → CycleNeutral q) ∧ ¬CycleStable q ∧
    (∃ r : ℂ[X], q = (X - C 1) ^ 2 * r) := by
  have hroots := roots_of_blocks lam (· * ·) hq
  have hroot (i : Fin M) : p.IsRoot (lam i) := by rw [hp, roots_of_factors]; exact ⟨i, rfl⟩
  have hin {z : ℂ} (hz : p.IsRoot z) : q.IsRoot z := (hroots z).mpr (.inl hz)
  have hbound (h : ∀ z, p.IsRoot z → ‖z‖ ≤ 1) (z : ℂ) (hz : q.IsRoot z) : ‖z‖ ≤ 1 := by
    rcases (hroots z).mp hz with hz | ⟨ij, rfl⟩
    · exact h z hz
    · rw [norm_mul]
      calc
        _ ≤ 1 * ‖lam ij.val.2‖ := mul_le_mul_of_nonneg_right (h _ (hroot _)) (norm_nonneg _)
        _ ≤ 1 := by rw [one_mul]; exact h _ (hroot _)
  obtain ⟨i, hi⟩ := (roots_of_factors lam 1).mp (hp ▸ hphase)
  obtain ⟨s, hs⟩ := Polynomial.dvd_iff_isRoot.mpr hphase
  let c : ℂ[X] := ∏ ij : CorrelationIndex M, (X - C (lam ij.val.1 * lam ij.val.2))
  have hc : c.IsRoot 1 := (roots_of_factors _ _).mpr ⟨⟨(i, i), le_rfl⟩, by
    change (1 : ℂ) = lam i * lam i
    rw [← hi, one_mul]⟩
  obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hc
  have hsq : q = (X - C 1) ^ 2 * (s * r) := by
    change q = p * c at hq
    rw [hq, hs, hr]
    ring
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ⟨s * r, hsq⟩⟩
  · intro h
    by_contra h'
    obtain ⟨z, hz, hzpos⟩ := h
    exact (not_lt_of_ge (hbound (fun a ha => le_of_not_gt fun hgt => h' ⟨a, ha, hgt⟩) z hz))
      hzpos
  · rintro ⟨z, hz, hzpos⟩
    exact ⟨z, hin hz, hzpos⟩
  · rintro ⟨r', hr', h⟩
    refine ⟨hbound ?_, 1, hin hphase, norm_one⟩
    intro z hz
    rw [hr', Polynomial.IsRoot.def, Polynomial.eval_mul, mul_eq_zero,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hz
    rcases hz with rfl | hz
    · exact norm_one.le
    · exact (h _ hz).le
  · intro h
    exact ⟨hbound h.1, 1, hin hphase, norm_one⟩
  · rintro ⟨r', hr', h⟩
    have he : r' = (X - C 1) * (s * r) := by
      apply mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (1 : ℂ))
      calc
        (X - C 1) * r' = q := hr'.symm
        _ = (X - C 1) * ((X - C 1) * (s * r)) := by rw [hsq, pow_two, mul_assoc]
    have hr1 : r'.IsRoot 1 := Polynomial.dvd_iff_isRoot.mp ⟨_, he⟩
    simpa using h 1 hr1

end RootCriteria

section FundamentalMatrices

open scoped NNReal

private theorem linear_solution_unique {ι : Type*} [Fintype ι]
    {ε : ℝ} (hε : 0 < ε) {A : ℝ → Matrix ι ι ℝ} (hA : Continuous A) {u v : ℝ → ι → ℝ}
    (hu : ∀ t, HasDerivAt u (A t *ᵥ u t) t) (hv : ∀ t, HasDerivAt v (A t *ᵥ v t) t)
    (h0 : u 0 = v 0) (t : ℝ) : u t = v t := by
  classical
  let L : Matrix ι ι ℝ →L[ℝ] (ι → ℝ) →L[ℝ] (ι → ℝ) :=
    LinearMap.toContinuousLinearMap
      (LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toLin'.toLinearMap)
  let r : ℝ := |t| + ε
  have hr : 0 < r := add_pos_of_nonneg_of_pos (abs_nonneg t) hε
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -r) (b := r)).exists_bound_of_continuousOn
    (L.continuous.comp hA).continuousOn
  let B : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  have huniq := ODE_solution_unique_of_mem_Ioo
    (v := fun s z => A s *ᵥ z) (s := fun _ => Set.univ) (K := B) (t₀ := 0)
    (a := -r) (b := r) (f := u) (g := v)
  refine huniq ?_ ?_ ?_ ?_ h0 (x := t) ?_
  · intro s hs
    apply ((L (A s)).lipschitzWith.weaken _).lipschitzOnWith
    exact (hC s (Set.Ioo_subset_Icc_self hs)).trans (le_max_left _ _)
  · exact ⟨neg_lt_zero.mpr hr, hr⟩
  · exact fun s _ => ⟨hu s, Set.mem_univ _⟩
  · exact fun s _ => ⟨hv s, Set.mem_univ _⟩
  · rcases abs_lt.mp (lt_add_of_pos_right |t| hε) with ⟨htl, htr⟩
    exact ⟨htl, htr⟩

private theorem fundamental_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Φ : ℝ → Matrix ι ι ℝ} (hΦ : IsFundamental A Φ) (v : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s => Φ s *ᵥ v) (A t *ᵥ (Φ t *ᵥ v)) t := by
  rw [Matrix.mulVec_mulVec]
  apply hasDerivAt_pi.mpr
  intro i
  exact HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    ((hasDerivAt_pi.mp (hasDerivAt_pi.mp (hΦ.2 t) i) j).mul_const (v j))

variable {M : ℕ}

private theorem correlation_propagator {A Φ : ℝ → Matrix (Fin M) (Fin M) ℝ}
    (hΦ : IsFundamental A Φ) (c : CorrelationIndex M → ℝ) (t : ℝ) :
    HasDerivAt (fun s => onSymm (congruence (Φ s) (Φ s)) *ᵥ c)
      (onSymm (lyapunov (A t)) *ᵥ (onSymm (congruence (Φ t) (Φ t)) *ᵥ c)) t := by
  let D := expandSymm c
  let E := fun s => congruence (Φ s) (Φ s) D
  have hΦ' : HasDerivAt Φ (A t * Φ t) t := hΦ.2 t
  have hE := hasDerivAt_matrix_mul
    (hasDerivAt_matrix_mul hΦ' (hasDerivAt_const t D)) (hasDerivAt_transpose hΦ')
  have hderiv : ((A t * Φ t) * D + Φ t * 0) * (Φ t).transpose +
      Φ t * D * (A t * Φ t).transpose = lyapunov (A t) (E t) := by
    simp only [lyapunov_apply, E, congruence_apply, Matrix.mul_zero, add_zero,
      Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hderiv] at hE
  simp only [onSymm_mulVec]
  change HasDerivAt (fun s => readSymm (E s))
    (readSymm (lyapunov (A t) (expandSymm (readSymm (E t))))) t
  rw [expand_readSymm (X := E t) (congruence_symmetric (Φ t) D (expandSymm_transpose c))]
  apply hasDerivAt_pi.mpr
  intro p
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp hE p.val.1) p.val.2

private theorem correlation_propagator_zero {A Φ : ℝ → Matrix (Fin M) (Fin M) ℝ}
    (hΦ : IsFundamental A Φ) (c : CorrelationIndex M → ℝ) :
    onSymm (congruence (Φ 0) (Φ 0)) *ᵥ c = c := by
  rw [hΦ.1, onSymm_mulVec, congruence_apply, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
    read_expandSymm]

private theorem fundamental_blocks {ε : ℝ} (hε : 0 < ε) {A Φ : ℝ → Matrix (Fin M) (Fin M) ℝ}
    {J Ξ : ℝ → Matrix (MomentIndex M) (MomentIndex M) ℝ}
    (hA : Continuous A) (hΦ : IsFundamental A Φ) (hΞ : IsFundamental J Ξ)
    (hmean : ∀ t z, J t *ᵥ uncorrelated M z = uncorrelated M (A t *ᵥ z))
    (hcorr : ∀ t y, (J t *ᵥ y) ∘ Sum.inr = onSymm (lyapunov (A t)) *ᵥ (y ∘ Sum.inr))
    (hJ : Continuous J) (t : ℝ) :
    ∃ B, Ξ t = fromBlocks (Φ t) B 0 (onSymm (congruence (Φ t) (Φ t))) := by
  have hC : Continuous (fun s => onSymm (lyapunov (A s))) := by
    apply continuous_pi fun i => continuous_pi fun j => ?_
    simp only [onSymm_apply, lyapunov_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply]
    have hentry (i j : Fin M) : Continuous (fun s => A s i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp hA)
    fun_prop
  have hleft (z : Fin M → ℝ) :
      Ξ t *ᵥ uncorrelated M z = uncorrelated M (Φ t *ᵥ z) := by
    apply linear_solution_unique hε hJ (fundamental_mulVec hΞ _) ?_ ?_ t
    · intro s
      rw [hmean]
      apply hasDerivAt_pi.mpr
      intro p
      cases p with
      | inl i => exact hasDerivAt_pi.mp (fundamental_mulVec hΦ z s) i
      | inr p => exact hasDerivAt_const _ _
    · rw [hΞ.1, hΦ.1, Matrix.one_mulVec, Matrix.one_mulVec]
  have hright (y : MomentIndex M → ℝ) :
      (Ξ t *ᵥ y) ∘ Sum.inr = onSymm (congruence (Φ t) (Φ t)) *ᵥ (y ∘ Sum.inr) := by
    apply linear_solution_unique hε hC ?_ (correlation_propagator hΦ _) ?_ t
    · intro s
      rw [← hcorr]
      exact hasDerivAt_pi.mpr fun p => hasDerivAt_pi.mp (fundamental_mulVec hΞ y s) (.inr p)
    · rw [hΞ.1, Matrix.one_mulVec, correlation_propagator_zero hΦ]
  exact fromBlocks_of_actions hleft hright

private theorem phase_fixed {ε : ℝ} (hε : 0 < ε) {F : (Fin M → ℝ) → Fin M → ℝ}
    (hF : Differentiable ℝ F)
    {T : ℝ} {ν : ℝ → Fin M → ℝ} {Φ : ℝ → Matrix (Fin M) (Fin M) ℝ}
    (hν : IsIntegralCurve ν (fun _ => F)) (hT : Function.Periodic ν T)
    (hA : Continuous (fun t => jacobian F (ν t)))
    (hΦ : IsFundamental (fun t => jacobian F (ν t)) Φ) : Φ T *ᵥ F (ν 0) = F (ν 0) := by
  have h := linear_solution_unique hε hA (fundamental_mulVec hΦ (F (ν 0))) (v := fun s => F (ν s))
    (fun s => by
      rw [jacobian_mulVec]
      exact (hF (ν s)).hasFDerivAt.comp_hasDerivAt s (hν s))
    (by rw [hΦ.1, Matrix.one_mulVec]) T
  have hper : ν T = ν 0 := by simpa using hT 0
  simpa [hper] using h

private theorem characteristic_root_one {A : Matrix (Fin M) (Fin M) ℝ} {v : Fin M → ℝ}
    (hv : v ≠ 0) (h : A *ᵥ v = v) : (characteristic A).IsRoot 1 := by
  let B := A.map Complex.ofRealHom
  let u := fun i => (v i : ℂ)
  have hu : u ≠ 0 := by
    intro he
    apply hv
    funext i
    exact Complex.ofReal_injective (congrFun he i)
  have hBu : B *ᵥ u = u := by
    funext i
    change (A.map Complex.ofRealHom *ᵥ (Complex.ofRealHom ∘ v)) i = (v i : ℂ)
    rw [← RingHom.map_mulVec, h]
    rfl
  have he : Module.End.HasEigenvector B.toLin' 1 u := by
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply,
      one_smul]
    exact ⟨hBu, hu⟩
  change B.charpoly.IsRoot 1
  rw [← Matrix.charpoly_toLin']
  exact (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp
    (Module.End.hasEigenvalue_of_hasEigenvector he)

end FundamentalMatrices


/-- **Stability of uncorrelated Wilson–Cowan solutions.** Take at least one population,
positive relaxation rates `α_i` and smooth gains. Every WC solution on any time
set lifts to the infinite-size moment model. At every moment state, the correlation field is
`A * Δ + Δ * A.transpose`, where `A` is the WC Jacobian at the mean coordinates (Lemma 1;
its entries carry `f_i'(Σ_k w_ik x_k + I_i)`, with the input `I_i` of eq. (5) that Lemma 1
leaves implicit).
Zero-correlation equilibria have the same three
spectral stability classifications and have the WC eigenvalues together with their unordered
pairwise sums, counted with multiplicity. For nonconstant periodic solutions, instability is
preserved; a stable WC cycle has neutral Floquet stability in the moment model, and no
zero-correlation cycle is exponentially orbitally stable. Its phase tangent supplies a nonzero
unit-multiplier direction for the induced correlation evolution.

Correlations are symmetric: there are `M * (M + 1) / 2` independent entries. Thus pairwise
sums are indexed by `i ≤ j`; the source's full-matrix vectorization has extra copies of the
same spectral values. In particular, `M = 1` gives `λ, 2λ`, with
`λ = -α + w * f'(w * ν + I)`, and `M = 2` with WC eigenvalues `±iω` gives
`±iω, ±2iω, 0`, counted with multiplicity. Smooth gains suffice for this result; the source
calls their sigmoid shape typical and imposes no particular sigmoid formula here.

"Neutral" follows the source's spectral definition, not nonlinear Lyapunov stability.
Cycle stability is orbital: the phase multiplier is removed before testing contraction.
The positive period and nonzero phase tangent exclude equilibria masquerading as cycles.

Source: J. D. Touboul and G. B. Ermentrout, "Finite-size and correlation-induced effects in
mean-field dynamics", Journal of Computational Neuroscience 31 (2011), 453–484,
Theorem 1 and its proof, Lemma 1, and Proposition 1;
https://doi.org/10.1007/s10827-011-0320-5, preprint https://arxiv.org/abs/1008.2839. -/
public theorem uncorrelated_stability (M : ℕ) (hM : 0 < M)
    (w : Matrix (Fin M) (Fin M) ℝ) (α I : Fin M → ℝ) (f : Fin M → ℝ → ℝ)
    (hα : ∀ i, 0 < α i) (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    let F := wcField M w α I f
    let G := momentField M w α I f
    (∀ ν : Fin M → ℝ, ∀ i j,
      jacobian F ν i j = (if i = j then -α i else 0) +
        deriv (f i) (input M w I ν i) * w i j) ∧
    (∀ (x : MomentIndex M → ℝ) (p : CorrelationIndex M),
      let A := jacobian F (x ∘ Sum.inl)
      let Δ := Matrix.of (correlation M x)
      G x (.inr p) = (A * Δ + Δ * A.transpose) p.val.1 p.val.2) ∧
    (∀ (U : Set ℝ) (ν : ℝ → Fin M → ℝ),
      IsIntegralCurveOn ν (fun _ => F) U →
      IsIntegralCurveOn (fun s => uncorrelated M (ν s)) (fun _ => G) U) ∧
    (∀ ν : Fin M → ℝ, (G (uncorrelated M ν) = 0 ↔ F ν = 0) ∧
      (F ν = 0 →
        let p := characteristic (jacobian F ν)
        let q := characteristic (jacobian G (uncorrelated M ν))
        (EquilibriumStable q ↔ EquilibriumStable p) ∧
        (EquilibriumUnstable q ↔ EquilibriumUnstable p) ∧
        (EquilibriumNeutral q ↔ EquilibriumNeutral p) ∧
        ∃ lam : Fin M → ℂ,
          p = ∏ i, (X - C (lam i)) ∧
          q = (∏ i, (X - C (lam i))) *
            ∏ ij : CorrelationIndex M, (X - C (lam ij.val.1 + lam ij.val.2)))) ∧
    (∀ (T : ℝ) (ν : ℝ → Fin M → ℝ), 0 < T → Function.Periodic ν T →
      (∃ s t, ν s ≠ ν t) → IsIntegralCurve ν (fun _ => F) → F (ν 0) ≠ 0 →
      ∀ (Φ : ℝ → Matrix (Fin M) (Fin M) ℝ)
        (Ξ : ℝ → Matrix (MomentIndex M) (MomentIndex M) ℝ),
      IsFundamental (fun t => jacobian F (ν t)) Φ →
      IsFundamental (fun t => jacobian G (uncorrelated M (ν t))) Ξ →
      let p := characteristic (Φ T)
      let q := characteristic (Ξ T)
      (CycleUnstable q ↔ CycleUnstable p) ∧
      (CycleStable p → CycleNeutral q) ∧
      (CycleNeutral p → CycleNeutral q) ∧
      ¬CycleStable q ∧
      (∃ r : ℂ[X], q = (X - C 1) ^ 2 * r) ∧
      let v := F (ν 0)
      Matrix.IsSymm (Matrix.vecMulVec v v) ∧ Matrix.vecMulVec v v ≠ 0 ∧
      Φ T * Matrix.vecMulVec v v * (Φ T).transpose = Matrix.vecMulVec v v)
    := by
  dsimp only
  refine ⟨wc_entries w α I f hf, ?_, fun _ _ => lift_curve w α I f, ?_, ?_⟩
  · intro x p
    rw [correlation_field w α I f hf, lyapunov_apply]
  · intro ν
    refine ⟨?_, ?_⟩
    · rw [field_embed]
      constructor
      · intro h
        funext i
        exact congrFun h (.inl i)
      · intro h
        rw [h]
        funext p
        cases p <;> rfl
    · intro _
      let A := jacobian (wcField M w α I f) ν
      let J := jacobian (momentField M w α I f) (uncorrelated M ν)
      obtain ⟨B, hB⟩ := fromBlocks_of_actions
        (moment_jacobian_mean w α I f hf ν) (moment_jacobian_corr w α I f hf ν)
      obtain ⟨lam, hp, hd, _⟩ := symmetric_charpolys (A.map Complex.ofReal)
      have hq : characteristic J =
          characteristic A * ∏ ij : CorrelationIndex M,
            (X - C (lam ij.val.1 + lam ij.val.2)) := by
        change J = fromBlocks A B 0 (onSymm (lyapunov A)) at hB
        rw [hB, characteristic_fromBlocks, characteristic_lyapunov, hd]
      have hc := equilibrium_criteria lam hp hq
      exact ⟨hc.1, hc.2.1, hc.2.2, lam, hp, hq.trans (congrArg (· * _) hp)⟩
  · intro T ν _ hT _ hν hv Φ Ξ hΦ hΞ
    let F := wcField M w α I f
    let G := momentField M w α I f
    let A := fun t => jacobian F (ν t)
    let J := fun t => jacobian G (uncorrelated M (ν t))
    have hνc : Continuous ν := continuous_iff_continuousAt.mpr fun t => (hν t).continuousAt
    have hAc : Continuous A := (wc_jacobian_smooth w α I f hf).continuous.comp hνc
    have hunc : Continuous (fun t => uncorrelated M (ν t)) := by
      apply continuous_pi
      intro p
      cases p with
      | inl i => exact (continuous_apply i).comp hνc
      | inr p => exact continuous_const
    have hJc : Continuous J := by
      apply continuous_pi fun i => continuous_pi fun j => ?_
      change Continuous
        (fun t => ((fderiv ℝ G (uncorrelated M (ν t))) (Pi.single j 1)) i)
      have hg := (moment_smooth w α I f hf).continuous_fderiv (by simp)
      exact (continuous_apply i).comp ((hg.comp hunc).clm_apply continuous_const)
    have hε : 0 < (α ⟨0, hM⟩)⁻¹ := inv_pos.mpr (hα _)
    obtain ⟨B, hB⟩ := fundamental_blocks hε hAc hΦ hΞ
      (fun t => moment_jacobian_mean w α I f hf (ν t))
      (fun t => moment_jacobian_corr w α I f hf (ν t)) hJc T
    obtain ⟨lam, hp, _, hd⟩ := symmetric_charpolys ((Φ T).map Complex.ofReal)
    have hq : characteristic (Ξ T) =
        characteristic (Φ T) * ∏ ij : CorrelationIndex M,
          (X - C (lam ij.val.1 * lam ij.val.2)) := by
      rw [hB, characteristic_fromBlocks, characteristic_congruence, hd]
    let v := F (ν 0)
    have hfix : Φ T *ᵥ v = v :=
      phase_fixed hε ((wc_smooth w α I f hf).differentiable (by simp)) hν hT hAc hΦ
    have hc := cycle_criteria lam hp hq (characteristic_root_one hv hfix)
    refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, ?_, ?_, ?_⟩
    · ext i j
      exact mul_comm (v j) (v i)
    · intro he
      apply hv
      funext i
      have hz : v i * v i = 0 := congrFun (congrFun he i) i
      exact (mul_eq_zero.mp hz).elim id id
    · rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose, hfix]

end

end WantedExt.Biology.WilsonCowanStabilityWanted
