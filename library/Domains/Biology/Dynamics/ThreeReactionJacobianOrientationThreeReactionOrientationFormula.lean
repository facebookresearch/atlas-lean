/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import Domains.Biology.Dynamics.ThreeReactionJacobianOrientationRankTwoSaddlesNoNonnegPeriodicOrbit

import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.Topology.Homotopy.Lifting

/-!
# The Jacobian orientation formula for three reactions

At a positive equilibrium of a rank-two, three-reaction network, the reduced Jacobian
determinant is a weighted sum of two-row stoichiometric minors. In two species its sign
is determined by the orientations of the reaction and source triangles. Opposite orientations
also exclude nonconstant periodic orbits in the closed nonnegative orthant.
-/

@[expose] public section

namespace WantedExt.Biology.ThreeReactionJacobianOrientationWanted

open scoped Matrix
open MathlibExt.Biology.Dynamics.ComplexBalanced

/-- The `2 × 2` minor of `Γt` on rows `i, j` (both columns). -/
def minor2 {n : ℕ} (Γt : Matrix (Fin n) (Fin 2) ℝ) (i j : Fin n) : ℝ :=
  Γt i 0 * Γt j 1 - Γt i 1 * Γt j 0

/-- `1 · (a × b)`: the sum of the components of the cross product, dotting with `(1, 1, 1)`. -/
def oneDotCross (a b : Fin 3 → ℝ) : ℝ :=
  ∑ k, crossProduct a b k

/-- The signed area (up to a factor of two) of the triangle with vertices `p 0, p 1, p 2` in
the plane: `det [p 1 - p 0, p 2 - p 0]`. -/
def triangleDet (p : Fin 3 → (Fin 2 → ℝ)) : ℝ :=
  Matrix.det !![p 1 0 - p 0 0, p 1 1 - p 0 1; p 2 0 - p 0 0, p 2 1 - p 0 1]

/-- Two planar triangles have the same orientation: both signed areas are nonzero with the same
sign. -/
def SameOrientation (q p : Fin 3 → (Fin 2 → ℝ)) : Prop :=
  0 < triangleDet q * triangleDet p

/-- Two planar triangles have opposite orientations: their signed areas are nonzero with
opposite signs. -/
def OppositeOrientation (q p : Fin 3 → (Fin 2 → ℝ)) : Prop :=
  triangleDet q * triangleDet p < 0

open Finset

private theorem fderiv_massActionField_apply {n : ℕ}
    (N : ReactionNetwork (Fin n) (Fin 3)) (κ : Fin 3 → ℝ)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (v : Fin n → ℝ) (i : Fin n) :
    fderiv ℝ (N.massActionField κ) x v i =
      ∑ j, stoichMatrix N i j * (κ j * ∏ k, x k ^ N.src j k) *
        ∑ k, (N.src j k : ℝ) / x k * v k := by
  classical
  have hp (j : Fin 3) (k : Fin n) :
      HasFDerivAt (fun y : Fin n → ℝ => y k ^ N.src j k)
        (((N.src j k : ℝ) * x k ^ (N.src j k - 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k) x := by
    let P := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k
    simpa [P, nsmul_eq_mul] using (P.hasFDerivAt (x := x)).pow (N.src j k)
  have hp' (j : Fin 3) :
      HasFDerivAt (fun y : Fin n → ℝ => ∏ k, y k ^ N.src j k)
        (∑ k, (∏ l ∈ univ.erase k, x l ^ N.src j l) •
          (((N.src j k : ℝ) * x k ^ (N.src j k - 1)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k)) x :=
    HasFDerivAt.finsetProd (fun k _ => hp j k)
  have hf : DifferentiableAt ℝ (N.massActionField κ) x := by
    apply differentiableAt_pi.mpr
    intro l
    exact (HasFDerivAt.sum (fun j (_ : j ∈ (univ : Finset (Fin 3))) =>
      ((hp' j).const_mul (κ j)).mul_const (stoichMatrix N l j))).differentiableAt
  let P := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
  have hi := (P.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  have heq : fderiv ℝ (N.massActionField κ) x v i =
      fderiv ℝ (fun y => N.massActionField κ y i) x v :=
    (congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L v) hi).symm
  rw [heq]
  have hfi := (HasFDerivAt.fun_sum (fun j (_ : j ∈ (univ : Finset (Fin 3))) =>
    ((hp' j).const_mul (κ j)).mul_const (stoichMatrix N i j))).fderiv
  change fderiv ℝ (fun y : Fin n → ℝ => ∑ j,
    (κ j * ∏ k, y k ^ N.src j k) * stoichMatrix N i j) x v = _
  rw [hfi]
  simp only [sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  apply sum_congr rfl
  intro j _
  simp only [mul_sum]
  apply sum_congr rfl
  intro k _
  have hk := mul_prod_erase (s := univ) (f := fun l => x l ^ N.src j l) (mem_univ k)
  rw [← hk]
  cases h : N.src j k with
  | zero => simp
  | succ p =>
    simp only [Nat.add_one_sub_one, pow_succ]
    field_simp [(hx k).ne']


private theorem det_rectangular_mul {n : ℕ} (B : Matrix (Fin 2) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin 2) ℝ) :
    (B * C).det = ∑ i, ∑ j, if i < j then
      (B 0 i * B 1 j - B 0 j * B 1 i) * minor2 C i j else 0 := by
  classical
  let f : Fin n → Fin n → ℝ := fun i j =>
    (B 0 i * B 1 j - B 0 j * B 1 i) * C i 0 * C j 1
  calc
    (B * C).det = ∑ i, ∑ j, f i j := by
      rw [Matrix.det_fin_two]
      simp only [Matrix.mul_apply, sum_mul, mul_sum]
      rw [sum_comm (f := fun i j : Fin n => B 0 j * C j 0 * (B 1 i * C i 1))]
      simp only [← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      dsimp [f]
      ring
    _ = ∑ i, ∑ j, ((if i < j then f i j else 0) + (if j < i then f i j else 0)) := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, not_lt_of_gt h]
      · simp [f]
      · simp [h, not_lt_of_gt h]
    _ = _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun i j : Fin n => if j < i then f i j else 0)]
      simp only [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      split <;> simp_all only [minor2, f, add_zero]
      ring

private theorem cross_weighted_minor (a b e f : Fin 3 → ℝ) (μ : ℝ) :
    (∑ j, a j * (μ * crossProduct a b j) * e j) *
        (∑ j, b j * (μ * crossProduct a b j) * f j) -
      (∑ j, a j * (μ * crossProduct a b j) * f j) *
        (∑ j, b j * (μ * crossProduct a b j) * e j) =
      μ ^ 2 * (crossProduct a b 0 * crossProduct a b 1 * crossProduct a b 2) *
        oneDotCross e f := by
  simp [oneDotCross, Fin.sum_univ_three, crossProduct, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  ring

private theorem orientation_factor (u : Fin 3 → ℝ) (μ : ℝ)
    (hpos : 0 < μ * u 0) (hs : (∀ j, 0 < u j) ∨ ∀ j, u j < 0) :
    μ ^ 2 * (u 0 * u 1 * u 2) = μ * |μ| * |u 0 * u 1 * u 2| := by
  rcases hs with h | h
  · have hm := pos_of_mul_pos_left hpos (h 0).le
    rw [abs_of_pos hm, abs_of_pos (mul_pos (mul_pos (h 0) (h 1)) (h 2)), pow_two]
  · have hm := neg_of_mul_pos_left hpos (h 0).le
    rw [abs_of_neg hm, abs_of_neg (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (h 0) (h 1))
      (h 2))]
    ring

private theorem reduced_formula {n : ℕ} (N : ReactionNetwork (Fin n) (Fin 3))
    (C : Matrix (Fin n) (Fin 2) ℝ) (c d : Fin n)
    (u κ : Fin 3 → ℝ) (x : Fin n → ℝ) (μ : ℝ)
    (hrank : Module.finrank ℝ N.stoichiometricSubspace = 2)
    (hΓ : ∀ i j, stoichMatrix N i j = C i 0 * stoichMatrix N c j +
      C i 1 * stoichMatrix N d j)
    (hC : C c 0 = 1 ∧ C c 1 = 0 ∧ C d 0 = 0 ∧ C d 1 = 1)
    (hu : u = crossProduct (fun j => stoichMatrix N c j) (fun j => stoichMatrix N d j))
    (hs : (∀ j, 0 < u j) ∨ ∀ j, u j < 0) (hκ : ∀ j, 0 < κ j)
    (hx : ∀ i, 0 < x i) (hrates : ∀ j, κ j * ∏ i, x i ^ N.src j i = μ * u j)
    (hJ : ∀ v ∈ N.stoichiometricSubspace,
      fderiv ℝ (N.massActionField κ) x v ∈ N.stoichiometricSubspace) :
    reducedJacobianDet N κ x = μ * |μ| * |u 0 * u 1 * u 2| *
      ∑ i, ∑ j, if i < j then minor2 C i j / (x i * x j) *
        oneDotCross (fun r => (N.src r i : ℝ)) (fun r => (N.src r j : ℝ)) else 0 := by
  classical
  let B : Matrix (Fin 2) (Fin n) ℝ := fun k i => ∑ j, stoichMatrix N (![c, d] k) j * (μ * u j) *
    ((N.src j i : ℝ) / x i)
  have hdet : reducedJacobianDet N κ x = (B * C).det := by
    -- Compare the reduced map with its matrix in the two selected coordinates.
    let S := N.stoichiometricSubspace
    let pick : (Fin n → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := LinearMap.pi fun k =>
      LinearMap.proj (R := ℝ) (![c, d] k)
    have hleft : pick.comp C.mulVecLin = LinearMap.id := by
      apply LinearMap.ext
      intro v
      funext k
      fin_cases k <;>
        simp [pick, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          hC.1, hC.2.1, hC.2.2.1, hC.2.2.2]
    have hspan : S ≤ LinearMap.range C.mulVecLin := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      refine ⟨![stoichMatrix N c j, stoichMatrix N d j], ?_⟩
      ext i
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        (show C i 0 * _ + C i 1 * _ = (N.prod j i : ℝ) - N.src j i from (hΓ i j).symm)
    have hrecon (v : S) : C.mulVecLin (pick v) = (v : Fin n → ℝ) := by
      obtain ⟨w, hw⟩ := hspan v.property
      rw [← hw]
      have := DFunLike.congr_fun hleft w
      simpa only [LinearMap.comp_apply, LinearMap.id_apply] using congrArg C.mulVecLin this
    have hinj : Function.Injective (pick.comp S.subtype) := by
      intro v w h
      apply Subtype.ext
      rw [← hrecon v, ← hrecon w]
      exact congrArg C.mulVecLin h
    have hdim : Module.finrank ℝ S = Module.finrank ℝ (Fin 2 → ℝ) := by
      simpa using hrank
    let E := LinearEquiv.ofBijective (pick.comp S.subtype)
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
    let J := (fderiv ℝ (N.massActionField κ) x).toLinearMap
    let Jred := LinearMap.codRestrict S (J.comp S.subtype) (fun v => hJ _ v.property)
    have hEB : E.toLinearMap.comp Jred = (B * C).mulVecLin.comp E.toLinearMap := by
      ext v k
      change J (v : Fin n → ℝ) (![c, d] k) = ((B * C).mulVecLin (pick v)) k
      rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVecLin_apply C, hrecon]
      simp only [J, ContinuousLinearMap.coe_coe, fderiv_massActionField_apply N κ hx,
        hrates, Matrix.mulVec, dotProduct, B, sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro i _
      ring
    have hconj : E.conj Jred = (B * C).mulVecLin := by
      apply LinearMap.ext
      intro w
      change E (Jred (E.symm w)) = _
      have he := DFunLike.congr_fun hEB (E.symm w)
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using he
    have hD : reducedJacobianDet N κ x = LinearMap.det Jred := by
      unfold reducedJacobianDet
      dsimp only
      split
      · rfl
      · rename_i h
        exact (h hJ).elim
    rw [hD, ← LinearMap.det_conj Jred E]
    change LinearMap.det (E.conj Jred) = _
    rw [hconj]
    exact LinearMap.det_toLin' _
  rw [hdet, det_rectangular_mul, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  split_ifs with hij
  · simp only [B, Matrix.cons_val_zero, Matrix.cons_val_one, div_eq_mul_inv, ← mul_assoc,
      ← sum_mul]
    have hf := cross_weighted_minor (fun r => stoichMatrix N c r)
      (fun r => stoichMatrix N d r) (fun r => (N.src r i : ℝ))
      (fun r => (N.src r j : ℝ)) μ
    rw [← hu] at hf
    have hμ : 0 < μ * u 0 := by
      rw [← hrates]
      exact mul_pos (hκ _) (prod_pos fun k _ => pow_pos (hx k) _)
    rw [← orientation_factor u μ hμ hs]
    simp only [← mul_assoc] at hf
    rw [mul_inv_rev]
    linear_combination (minor2 C i j * (x i)⁻¹ * (x j)⁻¹) * hf
  · simp

private theorem triangle_cross (p : Fin 3 → Fin 2 → ℝ) :
    triangleDet p = oneDotCross (fun r => p r 0) (fun r => p r 1) := by
  simp [triangleDet, Matrix.det_fin_two, oneDotCross, Fin.sum_univ_three, crossProduct]
  ring

private theorem two_species_det (N : ReactionNetwork (Fin 2) (Fin 3)) (u κ : Fin 3 → ℝ)
    (x : Fin 2 → ℝ) (μ : ℝ)
    (hu : u = crossProduct (fun r => stoichMatrix N 0 r) (fun r => stoichMatrix N 1 r))
    (hs : (∀ j, 0 < u j) ∨ ∀ j, u j < 0) (hk : ∀ j, 0 < κ j)
    (hx : ∀ i, 0 < x i) (hr : ∀ j, κ j * ∏ i, x i ^ N.src j i = μ * u j) :
    LinearMap.det (fderiv ℝ (N.massActionField κ) x).toLinearMap =
      μ * |μ| * |u 0 * u 1 * u 2| / (x 0 * x 1) *
        oneDotCross (fun r => (N.src r 0 : ℝ)) (fun r => (N.src r 1 : ℝ)) := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := fun i k =>
    (∑ j, stoichMatrix N i j * (μ * u j) * N.src j k) / x k
  have hB : (fderiv ℝ (N.massActionField κ) x).toLinearMap = B.mulVecLin := by
    apply LinearMap.ext
    intro v
    funext i
    change fderiv ℝ (N.massActionField κ) x v i = ∑ k, B i k * v k
    rw [fderiv_massActionField_apply N κ hx]
    simp only [hr, B, div_eq_mul_inv, mul_sum, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro j _
    ring
  rw [hB, show LinearMap.det B.mulVecLin = B.det from LinearMap.det_toLin' B,
    Matrix.det_fin_two]
  have hf := cross_weighted_minor (fun r => stoichMatrix N 0 r) (fun r => stoichMatrix N 1 r)
    (fun r => (N.src r 0 : ℝ)) (fun r => (N.src r 1 : ℝ)) μ
  rw [← hu] at hf
  have hpos : 0 < μ * u 0 := hr 0 ▸ mul_pos (hk 0) (prod_pos fun k _ => pow_pos (hx k) _)
  rw [← orientation_factor u μ hpos hs]
  dsimp only [B]
  simp only [div_eq_mul_inv, mul_inv_rev]
  linear_combination ((x 0)⁻¹ * (x 1)⁻¹) * hf

open Set Complex
open scoped ComplexConjugate

private theorem exists_curveLog {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] (f : A → ℂ) (hf : Continuous f) (hn : ∀ t, f t ≠ 0) :
    ∃ l : A → ℂ, Continuous l ∧ ∀ t, exp (l t) = f t := by
  let a : A := Classical.arbitrary A
  obtain ⟨l, ⟨_, he⟩, _⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨f, hf⟩ : C(A, ℂ)) (a₀ := a) (exp_log (hn a)) hn
  exact ⟨l, l.continuous, fun t => congrFun he t⟩

private theorem const_of_exp_const {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    {f : A → ℂ} (hf : Continuous f) (h : ∀ s t, exp (f s) = exp (f t)) (s t : A) :
    f s = f t :=
  Complex.isCoveringMap_exp.const_of_comp hf (fun s t => Subtype.ext (h s t)) s t

-- The imaginary increment of a continuous logarithm measures turning in radians.
private noncomputable def turn (T : ℝ) (f : ℝ → ℂ) : ℝ := by
  classical
  exact if h : ∃ l : ℝ → ℂ, Continuous l ∧ ∀ t, exp (l t) = f t then
    (h.choose T - h.choose 0).im else 0

private theorem turn_of_log {T : ℝ} {f l : ℝ → ℂ} (hl : Continuous l)
    (he : ∀ t, exp (l t) = f t) : turn T f = (l T - l 0).im := by
  have h : ∃ l : ℝ → ℂ, Continuous l ∧ ∀ t, exp (l t) = f t := ⟨l, hl, he⟩
  simp only [turn, dite_eq_left h]
  have hn (s) : f s ≠ 0 := he s ▸ exp_ne_zero _
  have e := const_of_exp_const (h.choose_spec.1.sub hl) (fun s t => by
    simp only [Pi.sub_apply, exp_sub, h.choose_spec.2, he, div_self (hn _)]) T 0
  change h.choose T - l T = h.choose 0 - l 0 at e
  congr 1
  linear_combination e

private theorem log_increment {f l : ℝ → ℂ} {T : ℝ}
    (hl : Continuous l) (he : ∀ t, exp (l t) = f t) (hp : Function.Periodic f T) (t : ℝ) :
    l (t + T) - l t = l T - l 0 := by
  have hc : Continuous (fun t => l (t + T) - l t) := by fun_prop
  have hn (s) : f s ≠ 0 := he s ▸ exp_ne_zero _
  simpa using const_of_exp_const hc (fun s t => by
    simp only [exp_sub, he, hp _, div_self (hn _)]) t 0

private theorem turn_homotopy {a b T : ℝ} (hab : a ≤ b) (H : ℝ → ℝ → ℂ)
    (hc : Continuous fun p : ℝ × ℝ => H p.1 p.2)
    (hn : ∀ s ∈ Icc a b, ∀ t, H s t ≠ 0)
    (hp : ∀ s ∈ Icc a b, H s T = H s 0) : turn T (H a) = turn T (H b) := by
  let clip (s : ℝ) := max a (min b s)
  have hm (s) : clip s ∈ Icc a b := ⟨le_max_left .., max_le hab (min_le_left ..)⟩
  have ha : clip a = a := by simp [clip, hab]
  have hb : clip b = b := by simp [clip, hab]
  obtain ⟨l, hl, he⟩ := exists_curveLog (fun p : ℝ × ℝ => H (clip p.1) p.2)
    (hc.comp (by dsimp [clip]; fun_prop : Continuous fun p : ℝ × ℝ => (clip p.1, p.2)))
    (fun p => hn _ (hm _) _)
  have ht (s) : turn T (H (clip s)) = (l (s, T) - l (s, 0)).im :=
    turn_of_log (hl.comp (by fun_prop : Continuous fun t : ℝ => (s, t))) (fun t => he (s, t))
  rw [← ha, ht, ← hb, ht]
  congr 1
  apply const_of_exp_const (f := fun s => l (s, T) - l (s, 0)) (by fun_prop)
  intro s t
  simp only [exp_sub, he, hp _ (hm _)]
  rw [div_self (hn _ (hm _) _), div_self (hn _ (hm _) _)]

private theorem turn_const (T : ℝ) {z : ℂ} (hz : z ≠ 0) : turn T (fun _ => z) = 0 := by
  rw [turn_of_log (l := fun _ => log z) continuous_const (fun _ => exp_log hz)]
  simp

private theorem turn_mul (T : ℝ) {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ t, f t ≠ 0) (hg0 : ∀ t, g t ≠ 0) :
    turn T (fun t => f t * g t) = turn T f + turn T g := by
  obtain ⟨l, hl, he⟩ := exists_curveLog f hf hf0
  obtain ⟨m, hm, hm'⟩ := exists_curveLog g hg hg0
  rw [turn_of_log (l := fun t => l t + m t) (hl.add hm) (fun t => by simp [exp_add, he, hm']),
    turn_of_log hl he, turn_of_log hm hm']
  simp only [add_im, sub_im]
  ring

private theorem turn_conj (T : ℝ) {f : ℝ → ℂ} (hf : Continuous f) (hn : ∀ t, f t ≠ 0) :
    turn T (fun t => conj (f t)) = -turn T f := by
  obtain ⟨l, hl, he⟩ := exists_curveLog f hf hn
  rw [turn_of_log (l := fun t => conj (l t)) (continuous_conj.comp hl)
    (fun t => by simp [exp_conj, he]), turn_of_log hl he]
  simp
  ring

private abbrev chord (f : ℝ → ℂ) (h t : ℝ) := f (t + h) - f t

private theorem turn_chord_ne_zero {T : ℝ} {z : ℝ → ℂ} (hc : Continuous z)
    (hp : Function.Periodic z T) (hn : ∀ t, chord z (T / 2) t ≠ 0) :
    turn T (chord z (T / 2)) ≠ 0 := by
  let h := T / 2
  let f := chord z h
  have ha (t) : f (t + h) = -f t := by
    simp only [f, chord, h, show t + T / 2 + T / 2 = t + T by ring, hp t]
    abel
  obtain ⟨l, hl, he⟩ := exists_curveLog f (by dsimp [f, chord]; fun_prop) hn
  have hinc (t) : l (t + h) - l t = l h - l 0 := by
    have ec (s) : exp (l (s + h) - l s) = -1 := by
      rw [exp_sub, he, he, ha, neg_div, div_self (hn s)]
    simpa using const_of_exp_const (f := fun s => l (s + h) - l s) (by fun_prop)
      (fun s t => (ec s).trans (ec t).symm) t 0
  intro hzero
  change turn T f = 0 at hzero
  rw [turn_of_log hl he] at hzero
  have hi := congrArg Complex.im (hinc h)
  rw [show h + h = T by dsimp [h]; ring] at hi
  have hi0 : (l h - l 0).im = 0 := by
    simp only [sub_im] at hzero hi ⊢
    linarith
  have en : exp (l h - l 0) = -1 := by
    rw [exp_sub, he, he, ← zero_add h, ha, neg_div, div_self (hn _)]
  have er := congrArg Complex.re en
  simp [exp_re, hi0] at er
  linarith [Real.exp_pos ((l h).re - (l 0).re)]

private theorem chord_turn_eq {z : ℝ → ℂ} {T : ℝ} (hT : 0 < T) (hc : Continuous z)
    (hp : Function.Periodic z T) (hn : ∀ t, z t ≠ 0)
    (hinj : ∀ s ∈ Ioo 0 T, ∀ t, chord z s t ≠ 0) (hw : turn T z ≠ 0) :
    turn T (chord z (T / 2)) = turn T z := by
  obtain ⟨l, hl, he⟩ := exists_curveLog z hc hn
  -- The lifted curve ends one nonzero logarithmic increment away from its starting point.
  -- Its chords can therefore deform to a constant chord of length one full period.
  let D := chord l
  let h := T / 2
  have hh : h ∈ Ioo 0 T := ⟨half_pos hT, half_lt_self hT⟩
  have hfull (t) : D T t = l T - l 0 := log_increment hl he hp t
  have hper (s t) : D s (t + T) = D s t := by
    have h₁ := hfull t
    have h₂ := hfull (t + s)
    dsimp only [D, chord] at *
    rw [show t + T + s = t + s + T by ring]
    linear_combination h₂ - h₁
  have hDn (s) (hs : s ∈ Ioo 0 T) (t) : D s t ≠ 0 := by
    intro h0
    apply hinj s hs t
    exact sub_eq_zero.mpr (by rw [← he, ← he, sub_eq_zero.mp h0])
  have hDc : Continuous fun p : ℝ × ℝ => D p.1 p.2 := by dsimp [D, chord]; fun_prop
  have hnon : l T - l 0 ≠ 0 := fun h0 => hw (by rw [turn_of_log hl he, h0, zero_im])
  have htD : turn T (D h) = 0 := by
    calc
      _ = turn T (D T) := turn_homotopy hh.2.le D hDc (fun s hs t => by
        rcases hs.2.eq_or_lt with rfl | hlt
        · rwa [hfull]
        · exact hDn s ⟨hh.1.trans_le hs.1, hlt⟩ t) (fun s _ => by simpa using hper s 0)
      _ = 0 := by rw [show D T = _ from funext hfull, turn_const T hnon]
  -- The divided difference of exp relates chords upstairs and downstairs, even at zero shift.
  let E := dslope exp 0
  have hE : Continuous E := continuous_iff_continuousAt.mpr fun z => by
    by_cases hz : z = 0
    · subst z
      exact continuousAt_dslope_same.mpr (differentiable_exp _)
    · exact (continuousAt_dslope_of_ne hz).mpr continuous_exp.continuousAt
  have hE0 : E 0 = 1 := by simp [E]
  have hid (v : ℂ) : v * E v = exp v - 1 := by
    simpa [E] using sub_smul_dslope exp 0 v
  have hprod (s t) : z t * (D s t * E (D s t)) = chord z s t := by
    rw [hid, exp_sub, he, he]
    dsimp only [chord]
    field_simp [hn t]
  have hEn (s) (hs : s ∈ Icc 0 h) (t) : E (D s t) ≠ 0 := by
    rcases hs.1.eq_or_lt with rfl | hpos
    · simp [D, chord, hE0]
    · intro h0
      apply hinj s ⟨hpos, hs.2.trans_lt hh.2⟩ t
      simp [← hprod, h0]
  have htE := turn_homotopy (T := T) hh.1.le (fun s t => E (D s t)) (hE.comp hDc)
    hEn (fun s _ => congrArg E (by simpa using hper s 0))
  have htE0 : (fun t => E (D 0 t)) = fun _ => (1 : ℂ) := by funext t; simp [D, chord, hE0]
  rw [htE0, turn_const T one_ne_zero] at htE
  have hdcont : Continuous (D h) := by dsimp [D, chord]; fun_prop
  rw [show chord z h = _ from (funext (hprod h)).symm,
    turn_mul T (g := fun t => D h t * E (D h t)) hc (hdcont.mul (hE.comp hdcont)) hn
      (fun t => mul_ne_zero (hDn h hh t) (hEn h ⟨hh.1.le, le_rfl⟩ t)),
    turn_mul T (g := fun t => E (D h t)) hdcont (hE.comp hdcont) (hDn h hh)
      (hEn h ⟨hh.1.le, le_rfl⟩), htD, ← htE]
  ring

private theorem tangent_chord_turn {z v : ℝ → ℂ} {T : ℝ} (hT : 0 < T)
    (hd : ∀ t, HasDerivAt z (v t) t) (hc : Continuous v) (hp : Function.Periodic v T)
    (hv : ∀ t, v t ≠ 0) (hn : ∀ s ∈ Ioo 0 T, ∀ t, chord z s t ≠ 0) :
    turn T v = turn T (chord z (T / 2)) := by
  let H (s t : ℝ) := ∫ r in (0 : ℝ)..1, v (s * r + t)
  have hH : Continuous fun p : ℝ × ℝ => H p.1 p.2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) r => v (p.1 * r + p.2)) (by unfold Function.uncurry; fun_prop) 0 1
  have he (s t : ℝ) : (s : ℂ) * H s t = chord z s t := by
    have h := intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1) v s t
    change s • (∫ r in (0 : ℝ)..1, v (s * r + t)) = chord z s t
    simpa only [mul_zero, zero_add, mul_one, chord, add_comm t s] using h.trans
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) (hc.intervalIntegrable _ _))
  have h0 : H 0 = v := by funext t; simp [H]
  have hh : T / 2 ∈ Ioo 0 T := ⟨half_pos hT, half_lt_self hT⟩
  have hnon (s) (hs : s ∈ Icc 0 (T / 2)) (t) : H s t ≠ 0 := by
    rcases hs.1.eq_or_lt with rfl | hpos
    · simpa only [h0] using hv t
    · intro hzero
      apply hn s ⟨hpos, hs.2.trans_lt hh.2⟩ t
      simp [← he, hzero]
  have ht := turn_homotopy (T := T) hh.1.le H hH hnon (fun s _ => by
    simp only [H, add_zero, hp _])
  have hconst : (↑(T / 2) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.1.ne'
  rw [h0] at ht
  rw [show chord z (T / 2) = _ from (funext (he _)).symm,
    turn_mul T (f := fun _ => (↑(T / 2) : ℂ)) (g := H (T / 2)) continuous_const
      (hH.comp (by fun_prop : Continuous fun t : ℝ => (T / 2, t))) (fun _ => hconst)
      (hnon _ ⟨hh.1.le, le_rfl⟩), turn_const T hconst, zero_add, ht]

private abbrev planeMap (a b z : ℂ) : ℂ := z.re * a + z.im * b

private abbrev area (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

private theorem planeMap_ne_zero {a b z : ℂ} (hd : area a b ≠ 0) (hz : z ≠ 0) :
    planeMap a b z ≠ 0 := by
  intro he
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp only [planeMap, add_re, re_ofReal_mul, zero_re] at hr
  simp only [planeMap, add_im, im_ofReal_mul, zero_im] at hi
  apply hz
  apply Complex.ext
  · apply (mul_eq_zero.mp (show area a b * z.re = 0 by
      dsimp [area]; linear_combination b.im * hr - b.re * hi)).resolve_left hd
  · apply (mul_eq_zero.mp (show area a b * z.im = 0 by
      dsimp [area]; linear_combination a.re * hi - a.im * hr)).resolve_left hd

private theorem turn_planeMap_pos {a b : ℂ} (hd : 0 < area a b) {f : ℝ → ℂ} {T : ℝ}
    (hc : Continuous f) (hn : ∀ t, f t ≠ 0) (hp : f T = f 0) :
    turn T (fun t => planeMap a b (f t)) = turn T f := by
  let m (s : ℝ) : ℂ := (1 - s : ℝ) * (a * I) + s * b
  have ha : a ≠ 0 := fun h => by simp [h, area] at hd
  have hm (s : ℝ) (hs : s ∈ Set.Icc 0 1) : 0 < area a (m s) := by
    have he : area a (m s) = (1 - s) * normSq a + s * area a b := by
      simp [m, area, normSq_apply, mul_re, mul_im]
      ring
    rw [he]
    rcases hs.1.eq_or_lt with rfl | h
    · simpa using normSq_pos.mpr ha
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2) (normSq_nonneg a))
        (mul_pos h hd)
  have ht := turn_homotopy (T := T) zero_le_one (fun s t => planeMap a (m s) (f t))
    (by dsimp [planeMap, m]; fun_prop) (fun s hs t => planeMap_ne_zero (hm s hs).ne' (hn t))
    (fun s _ => by rw [hp])
  have h0 : (fun t => planeMap a (m 0) (f t)) = fun t => a * f t := by
    funext t
    simp only [m, sub_zero, ofReal_one, ofReal_zero, one_mul, zero_mul, add_zero, planeMap]
    linear_combination a * (re_add_im (f t))
  rw [h0, turn_mul T continuous_const hc (fun _ => ha) hn, turn_const T ha, zero_add] at ht
  simpa [m] using ht.symm

private theorem turn_planeMap_neg {a b : ℂ} (hd : area a b < 0) {f : ℝ → ℂ} {T : ℝ}
    (hc : Continuous f) (hn : ∀ t, f t ≠ 0) (hp : f T = f 0) :
    turn T (fun t => planeMap a b (f t)) = -turn T f := by
  have hpos : 0 < area a (-b) := by dsimp [area] at *; simp; linarith
  have ht := turn_planeMap_pos (f := fun t => conj (f t)) hpos (continuous_conj.comp hc)
    (fun t => by simpa using hn t) (congrArg conj hp)
  simpa [planeMap, turn_conj T hc hn] using ht

private theorem turn_coords {f g : ℝ → ℂ} {T : ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ t, f t ≠ 0) (hg0 : ∀ t, g t ≠ 0) (hpf : f T = f 0) (hpg : g T = g 0)
    (hr : ∀ t, 0 ≤ (f t).re * (g t).re) (hi : ∀ t, 0 ≤ (f t).im * (g t).im) :
    turn T f = turn T g := by
  let H (s t : ℝ) : ℂ := (1 - s : ℝ) * f t + s * g t
  have hn (s : ℝ) (hs : s ∈ Set.Icc 0 1) (t) : H s t ≠ 0 := by
    rcases hs.2.eq_or_lt with rfl | hlt
    · simpa [H] using hg0 t
    intro he
    have h₁ := congrArg Complex.re he
    have h₂ := congrArg Complex.im he
    simp only [H, add_re, add_im, re_ofReal_mul, im_ofReal_mul, zero_re, zero_im] at h₁ h₂
    have aux (x y : ℝ) (h : 0 ≤ x * y) (hx : (1 - s) * x + s * y = 0) : x = 0 := by
      have hxy := mul_nonneg hs.1 h
      by_contra hn
      have hpos := mul_pos (sub_pos.mpr hlt) (sq_pos_of_ne_zero hn)
      nlinarith [congrArg (· * x) hx]
    exact hf0 t (Complex.ext (aux _ _ (hr t) h₁) (aux _ _ (hi t) h₂))
  have ht := turn_homotopy (T := T) zero_le_one H (by dsimp [H]; fun_prop) hn
    (fun s _ => by simp only [H, hpf, hpg])
  simpa [H] using ht

private theorem log_diff_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (Real.log a - Real.log b) * (a - b) := by
  rcases le_total a b with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Real.log_le_log ha h)) (sub_nonpos.mpr h)
  · exact mul_nonneg (sub_nonneg.mpr (Real.log_le_log hb h)) (sub_nonneg.mpr h)

private noncomputable abbrev logPoint (z : ℂ) : ℂ := ⟨Real.log z.re, Real.log z.im⟩

private theorem log_coordinates {z : ℝ → ℂ} {T h : ℝ} (hc : Continuous z)
    (hp : Function.Periodic z T) (hx : ∀ t, 0 < (z t).re) (hy : ∀ t, 0 < (z t).im)
    (hn : ∀ t, chord z h t ≠ 0) :
    let l := fun t => logPoint (z t)
    turn T (chord l h) = turn T (chord z h) := by
  intro l
  have hl : Continuous l := by
    have he : l = fun t => (Real.log (z t).re : ℂ) + Real.log (z t).im * I := by
      funext t
      exact (re_add_im (l t)).symm
    rw [he]
    exact (continuous_ofReal.comp ((continuous_re.comp hc).log fun t => (hx t).ne')).add
      ((continuous_ofReal.comp ((continuous_im.comp hc).log fun t => (hy t).ne')).mul
        continuous_const)
  have hlp (t) : l (t + T) = l t := by dsimp [l]; rw [hp]
  have hcomm : T + h = h + T := add_comm ..
  refine turn_coords (f := chord l h) (g := chord z h) ((hl.comp (continuous_id.add
    continuous_const)).sub hl) ((hc.comp (continuous_id.add continuous_const)).sub hc)
    ?_ hn ?_ ?_ ?_ ?_
  · intro t he
    apply hn t
    apply sub_eq_zero.mpr
    have eq := sub_eq_zero.mp he
    exact Complex.ext (Real.log_injOn_pos (hx _) (hx _) (congrArg Complex.re eq))
      (Real.log_injOn_pos (hy _) (hy _) (congrArg Complex.im eq))
  · simp [chord, hcomm, hlp, show l T = l 0 by simpa using hlp 0]
  · simp [chord, hcomm, hp _, show z T = z 0 by simpa using hp 0]
  · intro t
    exact log_diff_mul (hx _) (hx _)
  · intro t
    exact log_diff_mul (hy _) (hy _)

private abbrev State := Fin 2 → ℝ

private def asPlane (x : State) : ℂ := ⟨x 0, x 1⟩

private theorem asPlane_inj : Function.Injective asPlane := by
  intro x y he
  funext i
  fin_cases i
  · exact congrArg Complex.re he
  · exact congrArg Complex.im he

private theorem asPlane_formula (x : State) : asPlane x = (x 0 : ℂ) + x 1 * I :=
  (re_add_im (asPlane x)).symm

private theorem asPlane_cont : Continuous asPlane := by
  simp_rw [funext asPlane_formula]
  fun_prop

private theorem orbit_period {F : State → State} (hF : ContDiff ℝ 1 F) {γ : ℝ → State}
    {P : ℝ} (hP : 0 < P) (hp : Function.Periodic γ P) (hd : ∀ t, HasDerivAt γ (F (γ t)) t)
    (hn : ∃ t, γ t ≠ γ 0) : (∀ t, F (γ t) ≠ 0) ∧
      ∃ T > 0, Function.Periodic γ T ∧ ∀ s ∈ Ioo 0 T, ∀ t, γ (t + s) ≠ γ t := by
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  let S := γ '' Set.Icc 0 P
  have hm (t) : γ t ∈ S := by
    obtain ⟨u, hu, he⟩ := hp.exists_mem_Ico₀ hP t
    exact ⟨u, Ico_subset_Icc_self hu, he.symm⟩
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc.image hc) hF.locallyLipschitz.locallyLipschitzOn
  have uniq {g : ℝ → State} (hg : ∀ t, HasDerivAt g (F (g t)) t ∧ g t ∈ S)
      {t : ℝ} (he : g t = γ t) : g = γ :=
    ODE_solution_unique_univ (v := fun _ => F) (s := fun _ => S) (fun _ => hK)
      hg (fun t => ⟨hd t, hm t⟩) he
  constructor
  · intro t he
    have eq := uniq (g := fun _ => γ t)
      (fun r => ⟨he ▸ hasDerivAt_const r (γ t), hm t⟩) (t := t) rfl
    obtain ⟨s, hs⟩ := hn
    exact hs ((congrFun eq s).symm.trans (congrFun eq 0))
  let G : AddSubgroup ℝ :=
    { carrier := {s | Function.Periodic γ s}
      zero_mem' := by intro t; simp
      add_mem' := fun h₁ h₂ => h₁.add_period h₂
      neg_mem' := fun h => h.neg }
  have ht {s t : ℝ} (he : γ (t + s) = γ t) : s ∈ G := by
    have eq := uniq (g := fun t => γ (t + s))
      (fun u => ⟨HasDerivAt.comp_add_const u s (hd (u + s)), hm _⟩) he
    exact congrFun eq
  have hnd : ¬ Dense (G : Set ℝ) := by
    intro h
    have hsub : (G : Set ℝ) ⊆ {s | γ s = γ 0} := fun s hs =>
      (show Function.Periodic γ s from hs).eq
    obtain ⟨s, hs⟩ := hn
    exact hs (closure_minimal hsub (isClosed_eq hc continuous_const) (h s))
  obtain ⟨c, hgen⟩ := G.isAddCyclic_iff_exists_zmultiples_eq.mp
    (G.dense_or_isCyclic.resolve_left hnd)
  have hcn : c ≠ 0 := by
    intro he
    have hmP : P ∈ AddSubgroup.zmultiples c := hgen.symm ▸ (show P ∈ G from hp)
    exact hP.ne' (by simpa [he] using hmP)
  have hmT : |c| ∈ G := by
    have hcg : c ∈ G := hgen ▸ AddSubgroup.mem_zmultiples c
    rcases le_total 0 c with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h]
      exact G.neg_mem hcg
  refine ⟨|c|, abs_pos.mpr hcn, hmT, ?_⟩
  intro s hs t he
  have hmem := ht he
  rw [← hgen] at hmem
  obtain ⟨k, hk⟩ := hmem
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; linarith [hs.1]
  have hab : 1 ≤ |k| := Int.one_le_abs hk0
  have hab' : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hab
  change k • c = s at hk
  rw [zsmul_eq_mul] at hk
  rw [← hk] at hs
  have habs := abs_of_pos hs.1
  rw [abs_mul] at habs
  nlinarith [mul_le_mul_of_nonneg_right hab' (abs_nonneg c), hs.2]

private theorem chord_periodic {z : ℝ → ℂ} {T : ℝ} (hp : Function.Periodic z T) (h : ℝ) :
    Function.Periodic (chord z h) T := by
  intro t
  simp only [chord, add_right_comm t T h, hp _]

private theorem chord_cont {z : ℝ → ℂ} (hc : Continuous z) (h : ℝ) :
    Continuous (chord z h) := (hc.comp (continuous_id.add continuous_const)).sub hc

private theorem positive_curve_turn (N : ReactionNetwork (Fin 2) (Fin 3)) (κ : Fin 3 → ℝ)
    (hk : ∀ j, 0 < κ j) (x : ℝ → State) {T : ℝ} (hT : 0 < T)
    (hc : Continuous x) (hp : Function.Periodic x T) (hx : ∀ t i, 0 < x t i)
    (hinj : ∀ s ∈ Ioo 0 T, ∀ t, x (t + s) ≠ x t)
    (hopp : (stoichMatrix N 0 1 * stoichMatrix N 1 2 -
      stoichMatrix N 1 1 * stoichMatrix N 0 2) * triangleDet (fun j i => (N.src j i : ℝ)) < 0)
    (hn : ∀ t, asPlane (N.massActionField κ (x t)) ≠ 0)
    (ht : turn T (fun t => asPlane (N.massActionField κ (x t))) ≠ 0) :
    turn T (fun t => asPlane (N.massActionField κ (x t))) =
      -turn T (chord (fun t => asPlane (x t)) (T / 2)) := by
  let z t := asPlane (x t)
  let L t := logPoint (z t)
  let r (j : Fin 3) (t : ℝ) := κ j * ∏ i, x t i ^ N.src j i
  have hr (j t) : 0 < r j t := mul_pos (hk j) (prod_pos fun i _ => pow_pos (hx t i) _)
  have hrc (j) : Continuous (r j) := by dsimp [r]; fun_prop
  -- Dividing by the first rate gives two rate ratios. Their logarithms are affine in log x.
  let e t : ℂ := ⟨r 1 t / r 0 t, r 2 t / r 0 t⟩
  let v t := logPoint (e t)
  let A (i : Fin 2) : ℂ := ⟨(N.src 1 i : ℝ) - N.src 0 i, (N.src 2 i : ℝ) - N.src 0 i⟩
  let B (j : Fin 3) : ℂ := ⟨stoichMatrix N 0 j, stoichMatrix N 1 j⟩
  let w t := B 0 + planeMap (B 1) (B 2) (e t)
  have hba : area (B 1) (B 2) * area (A 0) (A 1) < 0 := by
    simpa [area, A, B, triangleDet, Matrix.det_fin_two, mul_comm] using hopp
  have hA : area (A 0) (A 1) ≠ 0 := fun h => by simp [h] at hba
  have hB : area (B 1) (B 2) ≠ 0 := fun h => by simp [h] at hba
  have hz (s) (hs : s ∈ Ioo 0 T) (t) : chord z s t ≠ 0 :=
    fun he => hinj s hs t (asPlane_inj (sub_eq_zero.mp he))
  have hL (s) (hs : s ∈ Ioo 0 T) (t) : chord L s t ≠ 0 := by
    intro he
    apply hz s hs t
    have he' := sub_eq_zero.mp he
    exact sub_eq_zero.mpr (Complex.ext
      (Real.log_injOn_pos (hx _ 0) (hx _ 0) (congrArg Complex.re he'))
      (Real.log_injOn_pos (hx _ 1) (hx _ 1) (congrArg Complex.im he')))
  have hlog (j t) : Real.log (r j t) = Real.log (κ j) +
      N.src j 0 * Real.log (x t 0) + N.src j 1 * Real.log (x t 1) := by
    dsimp only [r]
    rw [Fin.prod_univ_two, Real.log_mul (hk j).ne' (mul_ne_zero (pow_ne_zero _ (hx t 0).ne')
      (pow_ne_zero _ (hx t 1).ne')),
      Real.log_mul (pow_ne_zero _ (hx t 0).ne') (pow_ne_zero _ (hx t 1).ne')]
    simp [Real.log_pow, add_assoc]
  have hv (s t) : chord v s t = planeMap (A 0) (A 1) (chord L s t) := by
    apply Complex.ext <;>
      simp [chord, v, e, L, z, logPoint, asPlane, planeMap, A,
        Real.log_div (hr _ _).ne' (hr _ _).ne', hlog] <;> ring
  have he (s) (hs : s ∈ Ioo 0 T) (t) : chord e s t ≠ 0 := by
    intro h
    apply planeMap_ne_zero hA (hL s hs t)
    rw [← hv]
    exact sub_eq_zero.mpr (congrArg logPoint (sub_eq_zero.mp h))
  have hw (s t) : chord w s t = planeMap (B 1) (B 2) (chord e s t) := by
    simp only [chord, w, planeMap, sub_re, sub_im, ofReal_sub]
    ring
  have hwn (s) (hs : s ∈ Ioo 0 T) (t) : chord w s t ≠ 0 := by
    rw [hw]
    exact planeMap_ne_zero hB (he s hs t)
  have hfield (t) : asPlane (N.massActionField κ (x t)) = (r 0 t : ℂ) * w t := by
    have coord (i) : N.massActionField κ (x t) i =
        r 0 t * stoichMatrix N i 0 + r 1 t * stoichMatrix N i 1 + r 2 t * stoichMatrix N i 2 := by
      simp [r, ReactionNetwork.massActionField, Fin.sum_univ_three, stoichMatrix]
    apply Complex.ext <;>
      simp [asPlane, coord, w, planeMap, B, e] <;> field_simp [(hr 0 t).ne'] <;> ring
  have hec : Continuous e := by
    rw [show e = fun t => (r 1 t / r 0 t : ℝ) + (r 2 t / r 0 t : ℝ) * I from
      funext (fun t => (re_add_im (e t)).symm)]
    exact (continuous_ofReal.comp ((hrc 1).div (hrc 0) fun t => (hr 0 t).ne')).add
      ((continuous_ofReal.comp ((hrc 2).div (hrc 0) fun t => (hr 0 t).ne')).mul continuous_const)
  have hwc : Continuous w := by dsimp [w, planeMap]; fun_prop
  have hwp : Function.Periodic w T := fun t => by dsimp [w, e, r]; rw [hp]
  have hep : Function.Periodic e T := fun t => by dsimp [e, r]; rw [hp]
  have hzp : Function.Periodic z T := fun t => congrArg asPlane (hp t)
  have hlp : Function.Periodic L T := fun t => congrArg logPoint (hzp t)
  have hlc : Continuous L := by
    rw [show L = fun t => (Real.log (x t 0) : ℂ) + Real.log (x t 1) * I from
      funext fun t => (re_add_im (L t)).symm]
    exact (continuous_ofReal.comp (((continuous_apply 0).comp hc).log fun t => (hx t 0).ne')).add
      ((continuous_ofReal.comp (((continuous_apply 1).comp hc).log fun t => (hx t 1).ne')).mul
        continuous_const)
  have hwn0 (t) : w t ≠ 0 := fun h => hn t (by simp [hfield, h])
  have hturn : turn T (fun t => asPlane (N.massActionField κ (x t))) = turn T w := by
    rw [funext hfield, turn_mul T (f := fun t => (r 0 t : ℂ)) (continuous_ofReal.comp (hrc 0)) hwc
      (fun t => ofReal_ne_zero.mpr (hr 0 t).ne') hwn0]
    rw [turn_of_log (l := fun t => (Real.log (r 0 t) : ℂ))
      (continuous_ofReal.comp ((hrc 0).log fun t => (hr 0 t).ne'))
      (fun t => by simp [← ofReal_exp, Real.exp_log (hr 0 t)])]
    simp
  let h := T / 2
  have hh : h ∈ Ioo 0 T := ⟨half_pos hT, half_lt_self hT⟩
  have hwturn := chord_turn_eq hT hwc hwp hwn0 hwn (hturn ▸ ht)
  have heturn := log_coordinates (h := h) hec hep (fun t => div_pos (hr 1 t) (hr 0 t))
    (fun t => div_pos (hr 2 t) (hr 0 t)) (he h hh)
  have hlturn := log_coordinates (h := h) (asPlane_cont.comp hc) hzp (fun t => hx t 0)
    (fun t => hx t 1) (hz h hh)
  change turn T (chord v h) = turn T (chord e h) at heturn
  change turn T (chord L h) = turn T (chord z h) at hlturn
  change turn T (chord w h) = turn T w at hwturn
  rw [funext (hv h)] at heturn
  rw [funext (hw h)] at hwturn
  rw [hturn, ← hwturn, ← hlturn]
  rcases mul_neg_iff.mp hba with ⟨hb, ha⟩ | ⟨hb, ha⟩
  · rw [turn_planeMap_pos hb (chord_cont hec h) (he h hh) (chord_periodic hep h).eq, ← heturn,
      turn_planeMap_neg ha (chord_cont hlc h) (hL h hh) (chord_periodic hlp h).eq]
  · rw [turn_planeMap_neg hb (chord_cont hec h) (he h hh) (chord_periodic hep h).eq, ← heturn,
      turn_planeMap_pos ha (chord_cont hlc h) (hL h hh) (chord_periodic hlp h).eq]

private theorem no_periodic_orbit (N : ReactionNetwork (Fin 2) (Fin 3)) (κ : Fin 3 → ℝ)
    (hk : ∀ j, 0 < κ j)
    (hopp : (stoichMatrix N 0 1 * stoichMatrix N 1 2 -
      stoichMatrix N 1 1 * stoichMatrix N 0 2) * triangleDet (fun j i => (N.src j i : ℝ)) < 0) :
    ¬ HasNonnegPeriodicOrbit (N.massActionField κ) := by
  rintro ⟨P, γ, hP, hd, hp, hn, hnonneg⟩
  let F := N.massActionField κ
  have hF : ContDiff ℝ 1 F := by
    apply contDiff_pi.mpr
    intro i
    change ContDiff ℝ 1 (fun x : State => ∑ j, κ j * (∏ k, x k ^ N.src j k) * stoichMatrix N i j)
    fun_prop
  obtain ⟨hreg, T, hT, hper, hsimple⟩ := orbit_period hF hP hp hd hn
  have hγ : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  let z t := asPlane (γ t)
  let v t := asPlane (F (γ t))
  have hrv (t) : v t ≠ 0 := fun h => hreg t (asPlane_inj (h.trans (by rfl : 0 = asPlane 0)))
  have hcz : Continuous z := asPlane_cont.comp hγ
  have hcv : Continuous v := asPlane_cont.comp (hF.continuous.comp hγ)
  have hpz : Function.Periodic z T := fun t => congrArg asPlane (hper t)
  have hpv : Function.Periodic v T := fun t => congrArg (fun x => asPlane (F x)) (hper t)
  have hnz (s) (hs : s ∈ Ioo 0 T) (t) : chord z s t ≠ 0 :=
    fun he => hsimple s hs t (asPlane_inj (sub_eq_zero.mp he))
  let A : State →ₗ[ℝ] ℂ :=
    { toFun := asPlane
      map_add' := by intro x y; rfl
      map_smul' := by intro c x; apply Complex.ext <;> simp [asPlane, Complex.real_smul] }
  have hdv (t) : HasDerivAt z (v t) t :=
    (A.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hd t))
  have hv := tangent_chord_turn hT hdv hcv hpv hrv hnz
  have hv0 : turn T v ≠ 0 := hv ▸ turn_chord_ne_zero hcz hpz
    (hnz _ ⟨half_pos hT, half_lt_self hT⟩)
  -- Translate the orbit into the open orthant. Compactness keeps the field nonzero throughout.
  let H (s t : ℝ) := asPlane (F (fun i => γ t i + s))
  have hH : Continuous fun p : ℝ × ℝ => H p.1 p.2 :=
    asPlane_cont.comp (hF.continuous.comp (by fun_prop))
  have h0 : H 0 = v := by funext t; simp [H, v]
  have hne : ∀ᶠ s in nhds (0 : ℝ), ∀ t ∈ Set.Icc 0 T, H s t ≠ 0 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    exact hH.continuousAt.eventually_ne (by simpa [h0] using hrv t : H 0 t ≠ 0)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hne
  let ε := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hw (s) (hs : s ∈ Set.Icc 0 ε) (t) : H s t ≠ 0 := by
    obtain ⟨r, hr, he⟩ := hper.exists_mem_Ico₀ hT t
    have hb : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hs.2.trans_lt (half_lt_self hδ)
    simpa only [H, he] using hball hb r (Ico_subset_Icc_self hr)
  have hshift := turn_homotopy (T := T) hε.le H hH hw
    (fun s _ => by dsimp [H]; rw [hper.eq])
  rw [h0] at hshift
  let x (t : ℝ) : State := fun i => γ t i + ε
  have he := positive_curve_turn N κ hk x hT (by dsimp [x]; fun_prop)
    (fun t => by dsimp [x]; rw [hper])
    (fun t i => add_pos_of_nonneg_of_pos (hnonneg t i) hε)
    (fun s hs t h => hsimple s hs t (funext fun i => add_right_cancel (congrFun h i)))
    hopp (hw ε ⟨hε.le, le_rfl⟩) (hshift ▸ hv0)
  have hch : chord (fun t => asPlane (x t)) (T / 2) = chord z (T / 2) := by
    funext t
    apply Complex.ext <;> simp [chord, z, asPlane, x]
  rw [hch] at he
  change turn T (H ε) = -turn T (chord z (T / 2)) at he
  exact hv0 (by linarith)

/-- **Orientation formula for the Jacobian determinant of three-reaction networks.**
Let `N` be a mass-action network with `n` species and three reactions, with
nonnegative-integer source complexes `N.src j`, stoichiometric matrix `Γ` (column `j` is
`N.prod j - N.src j`) of rank two, and positive rate constants `κ`. Suppose the kernel of `Γ`
is spanned by a strictly positive (or strictly negative) vector `u = c × d`, where rows `c, d`
of `Γ` span its row space and `Γ = Γt [c; d]`. Then the reduced Jacobian determinant at a
positive equilibrium `xbar` with rate vector `κ ∘ xbar ^ src = μ u` is
`μ |μ| |u 0 u 1 u 2|` times `∑ i < j, minor2 Γt i j / (xbar i xbar j) * oneDotCross aᵢ aⱼ`,
where `aᵢ` is the vector of source coefficients of species `i`. For two species this is
`μ |μ| |u 0 u 1 u 2| / (xbar 0 xbar 1) * oneDotCross a₀ a₁`, using the ordered rows `0, 1` (the
paper's top-block-identity normalization, under which the minor is `1`). Hence in a planar
three-reaction system a nonzero determinant needs affinely independent source complexes;
`det J > 0` iff the reaction triangle has the same orientation as the source triangle; and
opposite orientations make every positive equilibrium a saddle (negative determinant) and
rule out periodic orbits in the closed nonnegative orthant. Differentiability at positive
states follows the source's standing assumptions; `Γt` has rank two since `Γ` does.

Source: M. Banaji, B. Boros, J. Hofbauer, "Oscillations in three-reaction quadratic
mass-action systems", Studies in Applied Mathematics (2024), Sections 2.5, 3.1 and 3.3,
equations (7) and (8), Lemma 2, https://doi.org/10.1111/sapm.12639. -/
public theorem threeReaction_orientationFormula :
    (∀ (n : ℕ) (N : ReactionNetwork (Fin n) (Fin 3)) (Γt : Matrix (Fin n) (Fin 2) ℝ)
      (c d : Fin n) (u : Fin 3 → ℝ) (κ : Fin 3 → ℝ) (xbar : Fin n → ℝ) (μ : ℝ),
      Module.finrank ℝ N.stoichiometricSubspace = 2 →
      (∀ i j, stoichMatrix N i j = Γt i 0 * stoichMatrix N c j + Γt i 1 * stoichMatrix N d j) →
      (Γt c 0 = 1 ∧ Γt c 1 = 0 ∧ Γt d 0 = 0 ∧ Γt d 1 = 1) →
      u = crossProduct (fun j => stoichMatrix N c j) (fun j => stoichMatrix N d j) →
      ((∀ j, 0 < u j) ∨ (∀ j, u j < 0)) →
      LinearMap.ker (stoichMatrix N).mulVecLin = Submodule.span ℝ {u} →
      (∀ j, 0 < κ j) →
      (∀ i, 0 < xbar i) →
      μ ≠ 0 →
      (∀ j, κ j * ∏ i, xbar i ^ N.src j i = μ * u j) →
      DifferentiableAt ℝ (N.massActionField κ) xbar →
      (∀ v ∈ N.stoichiometricSubspace,
        fderiv ℝ (N.massActionField κ) xbar v ∈ N.stoichiometricSubspace) →
      reducedJacobianDet N κ xbar =
        μ * |μ| * |u 0 * u 1 * u 2| *
          ∑ i, ∑ j, if i < j then
            minor2 Γt i j / (xbar i * xbar j) *
              oneDotCross (fun r => (N.src r i : ℝ)) (fun r => (N.src r j : ℝ))
          else 0) ∧
    (∀ (N : ReactionNetwork (Fin 2) (Fin 3)) (u : Fin 3 → ℝ) (κ : Fin 3 → ℝ),
      Module.finrank ℝ N.stoichiometricSubspace = 2 →
      u = crossProduct (fun j => stoichMatrix N 0 j) (fun j => stoichMatrix N 1 j) →
      ((∀ j, 0 < u j) ∨ (∀ j, u j < 0)) →
      LinearMap.ker (stoichMatrix N).mulVecLin = Submodule.span ℝ {u} →
      (∀ j, 0 < κ j) →
      (∀ (xbar : Fin 2 → ℝ) (μ : ℝ),
        (∀ i, 0 < xbar i) →
        μ ≠ 0 →
        (∀ j, κ j * ∏ i, xbar i ^ N.src j i = μ * u j) →
        DifferentiableAt ℝ (N.massActionField κ) xbar →
        LinearMap.det (fderiv ℝ (N.massActionField κ) xbar).toLinearMap =
          μ * |μ| * |u 0 * u 1 * u 2| / (xbar 0 * xbar 1) *
            oneDotCross (fun r => (N.src r 0 : ℝ)) (fun r => (N.src r 1 : ℝ))) ∧
      (∀ (xbar : Fin 2 → ℝ) (μ : ℝ),
        (∀ i, 0 < xbar i) →
        μ ≠ 0 →
        (∀ j, κ j * ∏ i, xbar i ^ N.src j i = μ * u j) →
        DifferentiableAt ℝ (N.massActionField κ) xbar →
        (LinearMap.det (fderiv ℝ (N.massActionField κ) xbar).toLinearMap ≠ 0 →
          triangleDet (fun j i => (N.src j i : ℝ)) ≠ 0)) ∧
      (∀ (xbar : Fin 2 → ℝ) (μ : ℝ),
        (∀ i, 0 < xbar i) →
        μ ≠ 0 →
        (∀ j, κ j * ∏ i, xbar i ^ N.src j i = μ * u j) →
        DifferentiableAt ℝ (N.massActionField κ) xbar →
        (0 < LinearMap.det (fderiv ℝ (N.massActionField κ) xbar).toLinearMap ↔
          SameOrientation (fun j i => stoichMatrix N i j) (fun j i => (N.src j i : ℝ)))) ∧
      (OppositeOrientation (fun j i => stoichMatrix N i j) (fun j i => (N.src j i : ℝ)) →
        (∀ (xbar : Fin 2 → ℝ),
          (∀ i, 0 < xbar i) →
          N.massActionField κ xbar = 0 →
          DifferentiableAt ℝ (N.massActionField κ) xbar →
          LinearMap.det (fderiv ℝ (N.massActionField κ) xbar).toLinearMap < 0) ∧
        ¬ HasNonnegPeriodicOrbit (N.massActionField κ)))
    := by
  constructor
  · intro n N C c d u κ x μ hd hΓ hC hu hs _ hk hx _ hr _ hJ
    exact reduced_formula N C c d u κ x μ hd hΓ hC hu hs hk hx hr hJ
  intro N u κ _ hu hs hker hk
  let p := fun (j : Fin 3) (i : Fin 2) => (N.src j i : ℝ)
  let q := fun (j : Fin 3) (i : Fin 2) => stoichMatrix N i j
  have harea : triangleDet q = u 0 + u 1 + u 2 := by
    rw [triangle_cross, hu]
    simp [q, oneDotCross, Fin.sum_univ_three]
  have hsign (x : Fin 2 → ℝ) (μ : ℝ) (hx : ∀ i, 0 < x i)
      (hr : ∀ j, κ j * ∏ i, x i ^ N.src j i = μ * u j) :
      ∃ a > 0, LinearMap.det (fderiv ℝ (N.massActionField κ) x).toLinearMap =
        a * (triangleDet q * triangleDet p) := by
    rw [two_species_det N u κ x μ hu hs hk hx hr, harea, triangle_cross p]
    have hp := mul_pos (hk 0) (prod_pos (s := univ) fun k _ => pow_pos (hx k) (N.src 0 k))
    rw [hr] at hp
    refine ⟨(μ / (u 0 + u 1 + u 2)) * |μ| * |u 0 * u 1 * u 2| / (x 0 * x 1), ?_, ?_⟩
    · rcases hs with h | h
      · have hm := pos_of_mul_pos_left hp (h 0).le
        have h0 := h 0
        have h1 := h 1
        have h2 := h 2
        have hx0 := hx 0
        have hx1 := hx 1
        positivity
      · have hm := neg_of_mul_pos_left hp (h 0).le
        have hn := div_pos_of_neg_of_neg hm (add_neg (add_neg (h 0) (h 1)) (h 2))
        exact div_pos (mul_pos (mul_pos hn (abs_pos.mpr hm.ne))
          (abs_pos.mpr (mul_ne_zero (mul_ne_zero (h 0).ne (h 1).ne) (h 2).ne)))
          (mul_pos (hx 0) (hx 1))
    · have hn : u 0 + u 1 + u 2 ≠ 0 := hs.elim
        (fun h => (add_pos (add_pos (h 0) (h 1)) (h 2)).ne')
        (fun h => (add_neg (add_neg (h 0) (h 1)) (h 2)).ne)
      dsimp only [p]
      field_simp [hn, (hx 0).ne', (hx 1).ne']
  refine ⟨fun x μ hx _ hr _ => two_species_det N u κ x μ hu hs hk hx hr, ?_, ?_, ?_⟩
  · intro x μ hx _ hr _ hD hz
    obtain ⟨a, _, ha⟩ := hsign x μ hx hr
    change triangleDet p = 0 at hz
    exact hD (by simp [ha, hz])
  · intro x μ hx _ hr _
    obtain ⟨a, ha, he⟩ := hsign x μ hx hr
    rw [he, mul_pos_iff_of_pos_left ha]
    rfl
  intro hop
  constructor
  · intro x hx heq _
    let rates := fun j => κ j * ∏ i, x i ^ N.src j i
    have hmem : rates ∈ LinearMap.ker (stoichMatrix N).mulVecLin := by
      apply LinearMap.mem_ker.mpr
      funext i
      simpa [rates, Matrix.mulVec, dotProduct, mul_comm, ReactionNetwork.massActionField,
        stoichMatrix] using congrFun heq i
    rw [hker, Submodule.mem_span_singleton] at hmem
    obtain ⟨μ, hμ⟩ := hmem
    obtain ⟨a, ha, hd⟩ := hsign x μ hx (fun j => (congrFun hμ j).symm)
    exact hd ▸ mul_neg_of_pos_of_neg ha hop
  · apply no_periodic_orbit N κ hk
    have hz : u 0 = stoichMatrix N 0 1 * stoichMatrix N 1 2 -
        stoichMatrix N 1 1 * stoichMatrix N 0 2 := by simp [hu, crossProduct, mul_comm]
    rw [← hz]
    change triangleDet q * triangleDet p < 0 at hop
    rw [harea] at hop
    rcases hs with h | h
    · have hp := add_pos (add_pos (h 0) (h 1)) (h 2)
      exact mul_neg_of_pos_of_neg (h 0) (neg_of_mul_neg_right hop hp.le)
    · have hn := add_neg (add_neg (h 0) (h 1)) (h 2)
      exact mul_neg_of_neg_of_pos (h 0) (pos_of_mul_neg_right hop hn.le)

end WantedExt.Biology.ThreeReactionJacobianOrientationWanted
