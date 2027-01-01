/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HarmonicChernWeilFormulas
public import MathlibExt.AlgebraicGeometry.LocalConnectionCurvature
import Mathlib.GroupTheory.Perm.Fin

/-!
# Alternating derivatives of products of curvature entries

The derivative slot and the two arguments of the differentiated factor
cycle together. The other factors are unchanged.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
noncomputable section

namespace MathlibExt.AlgebraicGeometry.HarmonicChernWeilFormulas

open SmoothHarmonicBundleGeometry Equiv
open scoped ContDiff Matrix.Norms.Elementwise

variable {j p r : ℕ} {E : Type}

private theorem sum_omit (hp : 0 < p) (v : Fin (p + 1) → E) (F : E → (Fin p → E) → ℂ) :
    (∑ i : Fin (p + 1), (-1 : ℂ) ^ i.val *
      ∑ σ : Perm (Fin p), (σ.sign : ℤ) * F (v i) (i.removeNth v ∘ σ)) =
    ∑ π : Perm (Fin (p + 1)), (π.sign : ℤ) * F (v (π 0)) (fun k => v (π k.succ)) := by
  cases p with
  | zero => omega
  | succ n =>
    rw [← Equiv.sum_comp (Perm.decomposeFin' (n := n)).symm
      (fun π => ((π.sign : ℤ) : ℂ) * F (v (π 0)) (fun k => v (π k.succ))),
      Fintype.sum_prod_type]
    refine Fintype.sum_congr _ _ fun i => ?_
    rw [Finset.mul_sum]
    refine Fintype.sum_congr _ _ fun σ => ?_
    simp [Fin.removeNth, Function.comp_def, mul_assoc]

private theorem sum_rotate {n : ℕ} (ρ : Perm (Fin n)) (hρ : ρ.sign = 1)
    (F : Perm (Fin n) → ℂ) (h : ∀ π, F π + F (π * ρ) + F (π * ρ * ρ) = 0) :
    ∑ π, ((π.sign : ℤ) : ℂ) * F π = 0 := by
  let S := fun π : Perm (Fin n) => ((π.sign : ℤ) : ℂ) * F π
  have h1 : ∑ π, S (π * ρ) = ∑ π, S π := Equiv.sum_comp (Equiv.mulRight ρ) S
  have h2 : ∑ π, S (π * ρ * ρ) = ∑ π, S (π * ρ) :=
    Equiv.sum_comp (Equiv.mulRight ρ) (fun π => S (π * ρ))
  have hz : ∑ π, (S π + S (π * ρ) + S (π * ρ * ρ)) = 0 := by
    apply Finset.sum_eq_zero
    intro π _
    simp only [S, Perm.sign_mul, hρ, mul_one, ← mul_add, h π, mul_zero]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h2, h1] at hz
  apply (mul_eq_zero.mp (show (3 : ℂ) * (∑ π, S π) = 0 by linear_combination hz)).resolve_left
  norm_num

private theorem cyclic_factor (v : Fin (2 * j + 1) → E) (t : Fin j)
    (G : Fin j → E → E → ℂ) (H : E → E → E → ℂ)
    (hc : ∀ u v w, H u v w + H v w u + H w u v = 0) :
    ∑ π : Perm (Fin (2 * j + 1)), ((π.sign : ℤ) : ℂ) *
      ((∏ m ∈ Finset.univ.erase t,
          G m (v (π (pairFirst m).succ)) (v (π (pairSecond m).succ))) *
        H (v (π 0)) (v (π (pairFirst t).succ)) (v (π (pairSecond t).succ))) = 0 := by
  let a := (pairFirst t).succ
  let b := (pairSecond t).succ
  have ha : a ≠ 0 := Fin.succ_ne_zero _
  have hb : b ≠ 0 := Fin.succ_ne_zero _
  have hab : a ≠ b := by simp [a, b, pairFirst, pairSecond]
  let ρ := swap 0 b * swap 0 a
  have h0 : ρ 0 = a := by simp [ρ, swap_apply_of_ne_of_ne ha hab]
  have h1 : ρ a = b := by simp [ρ]
  have h2 : ρ b = 0 := by simp [ρ, swap_apply_of_ne_of_ne hb hab.symm]
  have hfix (i : Fin (2 * j + 1)) (h : i ≠ 0) (hi : i ≠ a) (hi' : i ≠ b) : ρ i = i := by
    simp only [ρ, Perm.mul_apply, swap_apply_of_ne_of_ne h hi, swap_apply_of_ne_of_ne h hi']
  let P := fun π : Perm (Fin (2 * j + 1)) => ∏ m ∈ Finset.univ.erase t,
    G m (v (π (pairFirst m).succ)) (v (π (pairSecond m).succ))
  have hP (π) : P (π * ρ) = P π := by
    refine Finset.prod_congr rfl fun m hm => ?_
    have hmt := (Finset.mem_erase.mp hm).1
    have hf : ρ (pairFirst m).succ = (pairFirst m).succ := by
      apply hfix _ (Fin.succ_ne_zero _) <;>
        simp [a, b, pairFirst, pairSecond, Fin.ext_iff] <;> omega
    have hs : ρ (pairSecond m).succ = (pairSecond m).succ := by
      apply hfix _ (Fin.succ_ne_zero _) <;>
        simp [a, b, pairFirst, pairSecond, Fin.ext_iff] <;> omega
    simp only [Perm.mul_apply, hf, hs]
  apply sum_rotate ρ (by simp [ρ, Perm.sign_swap ha.symm, Perm.sign_swap hb.symm])
  intro π
  change P π * H (v (π 0)) (v (π a)) (v (π b)) +
    P (π * ρ) * H (v ((π * ρ) 0)) (v ((π * ρ) a)) (v ((π * ρ) b)) +
    P (π * ρ * ρ) * H (v ((π * ρ * ρ) 0)) (v ((π * ρ * ρ) a)) (v ((π * ρ * ρ) b)) = 0
  simp only [hP, Perm.mul_apply, h0, h1, h2, ← mul_add, hc, mul_zero]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

private def ClosedAt (x : E) (α : E → (Fin p → E) → ℂ) : Prop :=
  (∀ v, ContDiffAt ℝ ∞ (fun y => α y v) x) ∧
    ∀ v : Fin (p + 1) → E,
      ∑ i, (-1 : ℂ) ^ i.val * fderiv ℝ (fun y => α y (i.removeNth v)) x (v i) = 0

private theorem ClosedAt.sum {ι : Type} [Fintype ι] {α : ι → E → (Fin p → E) → ℂ}
    (h : ∀ i, ClosedAt x (α i)) : ClosedAt x (fun y v => ∑ i, α i y v) := by
  refine ⟨fun v => ContDiffAt.sum fun i _ => (h i).1 v, fun v => ?_⟩
  have hd (v : Fin p → E) (i : ι) (_ : i ∈ Finset.univ) :=
    ((h i).1 v).differentiableAt (by simp)
  simp only [fderiv_fun_sum (hd _), sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ => (h i).2 v

private theorem ClosedAt.scale {α : E → (Fin p → E) → ℂ} (h : ClosedAt x α) (c : ℂ) :
    ClosedAt x (fun y v => c * α y v) := by
  refine ⟨fun v => contDiffAt_const.mul (h.1 v), fun v => ?_⟩
  have hd (w : Fin p → E) := (h.1 w).differentiableAt (by simp)
  simp only [fderiv_const_mul (hd _) c, smul_apply, smul_eq_mul, mul_left_comm _ c,
    ← Finset.mul_sum, h.2 v, mul_zero]

private theorem closed_product (hj : 0 < j) (G : Fin j → E → E → E → ℂ)
    (hs : ∀ t u v, ContDiffAt ℝ ∞ (fun y => G t y u v) x)
    (hc : ∀ t u v w,
      fderiv ℝ (fun y => G t y v w) x u + fderiv ℝ (fun y => G t y w u) x v +
        fderiv ℝ (fun y => G t y u v) x w = 0) :
    ClosedAt x (fun y (v : Fin (2 * j) → E) =>
      ∑ σ : Perm (Fin (2 * j)), ((σ.sign : ℤ) : ℂ) *
        ∏ m, G m y (v (σ (pairFirst m))) (v (σ (pairSecond m)))) := by
  let P := fun (v : Fin (2 * j) → E) (y : E) =>
    ∏ m, G m y (v (pairFirst m)) (v (pairSecond m))
  have hp (v) : ContDiffAt ℝ ∞ (P v) x := contDiffAt_prod fun m _ => hs m _ _
  have hm (v : Fin (2 * j) → E) (σ : Perm (Fin (2 * j))) (_ : σ ∈ Finset.univ) :=
    ((contDiffAt_const (c := ((σ.sign : ℤ) : ℂ))).mul (hp (v ∘ σ))).differentiableAt (by simp)
  refine ⟨fun v => ContDiffAt.sum fun σ _ => contDiffAt_const.mul (hp (v ∘ σ)), fun v => ?_⟩
  change ∑ i, (-1 : ℂ) ^ i.val *
    fderiv ℝ (fun y => ∑ σ : Perm (Fin (2 * j)),
      ((σ.sign : ℤ) : ℂ) * P (i.removeNth v ∘ σ) y) x (v i) = 0
  simp only [fderiv_fun_sum (hm _), sum_apply,
    fderiv_const_mul ((hp _).differentiableAt (by simp)), smul_apply, smul_eq_mul]
  rw [sum_omit (by omega : 0 < 2 * j) v (fun u w => fderiv ℝ (P w) x u)]
  have hd (w : Fin (2 * j) → E) (m : Fin j) (_ : m ∈ Finset.univ) :=
    (hs m (w (pairFirst m)) (w (pairSecond m))).differentiableAt (by simp)
  have hP (w) := fderiv_finsetProd (hd w)
  simp only [show ∀ w, fderiv ℝ (P w) x = _ from fun w => hP w, sum_apply, smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun t _ => ?_
  exact cyclic_factor v t (fun m => G m x)
    (fun u v w => fderiv ℝ (fun y => G t y v w) x u) (hc t)

variable {A : E → E →L[ℝ] Matrices r}

private theorem closed_polynomial (hj : 0 < j) (hA : ContDiffAt ℝ ∞ A x) (h0 : A x = 0) :
    ClosedAt x (fun y => chernWeilPolynomial r j (localCurvature A y)) := by
  unfold chernWeilPolynomial chernWeilSum
  apply ClosedAt.scale
  apply ClosedAt.sum
  intro f
  apply ClosedAt.sum
  intro τ
  let e (m : Fin j) : Matrices r →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ (f m) (f (τ m)))
  let G := fun (m : Fin j) (y u v : E) => e m (localCurvature A y u v)
  have hs (m u v) : ContDiffAt ℝ ∞ (fun y => G m y u v) x :=
    (e m).contDiff.contDiffAt.comp x (localCurvature_contDiffAt hA u v)
  have hd (m u v w) : fderiv ℝ (fun y => G m y v w) x u =
      e m (fderiv ℝ (fun y => localCurvature A y v w) x u) :=
    DFunLike.congr_fun (((e m).hasFDerivAt.comp x
      ((localCurvature_contDiffAt hA v w).differentiableAt (by simp)).hasFDerivAt).fderiv) u
  simp_rw [mul_assoc, ← Finset.mul_sum]
  apply ClosedAt.scale
  apply closed_product hj G hs
  intro m u v w
  rw [hd, hd, hd, ← map_add, ← map_add, localCurvature_cyclic hA h0, map_zero]

/-- At a zero of a complex connection matrix smooth at a point of a real normed
space, the real part of the degree-`j` curvature polynomial, for `0 < j`,
is smooth on each fixed tuple and has zero alternating derivative. -/
public theorem chernWeilPolynomial_normal (hj : 0 < j) (hA : ContDiffAt ℝ ∞ A x)
    (h0 : A x = 0) :
    (∀ v, ContDiffAt ℝ ∞ (fun y => (chernWeilPolynomial r j (localCurvature A y) v).re) x) ∧
    ∀ v : Fin (2 * j + 1) → E,
      ∑ i, (-1 : ℤ) ^ i.val • fderiv ℝ
        (fun y => (chernWeilPolynomial r j (localCurvature A y) (i.removeNth v)).re)
          x (v i) = 0 := by
  obtain ⟨hs, hc⟩ := closed_polynomial hj hA h0
  refine ⟨fun v => Complex.reCLM.contDiff.contDiffAt.comp x (hs v), fun v => ?_⟩
  have hd (w : Fin (2 * j) → E) (u : E) :
      fderiv ℝ (fun y => (chernWeilPolynomial r j (localCurvature A y) w).re) x u =
        (fderiv ℝ (fun y => chernWeilPolynomial r j (localCurvature A y) w) x u).re :=
    DFunLike.congr_fun (Complex.reCLM.hasFDerivAt.comp x
      ((hs w).differentiableAt (by simp)).hasFDerivAt).fderiv u
  simp only [hd, ← Complex.re_zsmul, ← Complex.re_sum]
  simpa [zsmul_eq_mul] using congrArg Complex.re (hc v)

end MathlibExt.AlgebraicGeometry.HarmonicChernWeilFormulas
