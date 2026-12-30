/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroup.ConjugacyClassOrbit
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.Group

/-!
# Polynomial maps and twisted conjugacy classes

A permutation `σ` of a basis of a free group `F` induces an automorphism of `F`. The integer-valued
polynomial maps on `F` that are constant on the classes `{w * x * (σ w)⁻¹}` separate these classes.
The separating map constructed here is a finite sum of coefficients of a trace on matrices over the
group ring of `F ⋊ ℤ`, where `t` generates `ℤ`. There the class of `x` corresponds to the conjugacy
class of `x t`.
-/

open Multiplicative SemidirectProduct Polynomial
open Group (IsPolynomialMap)
open MathlibExt.GroupTheory.PolynomialTrace.Internal

namespace MathlibExt.GroupTheory.TwistedConjugacyClass

section Paths

variable {R : Type*} [Ring R]

private theorem shear_shift (s a b : R) (h : s * a = b * s) (i j : Fin 3) (hij : i ≠ j) :
    C (Matrix.scalar (Fin 3) s) * (shear i j hij a).val =
      (shear i j hij b).val * C (Matrix.scalar (Fin 3) s) := by
  have hh : Matrix.scalar (Fin 3) s * Matrix.single i j a =
      Matrix.single i j b * Matrix.scalar (Fin 3) s := by
    ext k l
    simp only [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single_apply]
    split <;> simp [h]
  change C _ * (1 + C _ * X) = (1 + C _ * X) * C _
  rw [mul_add, add_mul, mul_one, one_mul, ← mul_assoc, ← map_mul, hh, map_mul, mul_assoc,
    mul_assoc, X_mul]

private theorem path_shift (s a b a' b' : R) (h : s * a = a' * s) (k : s * b = b' * s)
    (i j : Fin 3) (hij : i ≠ j) :
    C (Matrix.scalar (Fin 3) s) * (diagPath i j hij a b).val =
      (diagPath i j hij a' b').val * C (Matrix.scalar (Fin 3) s) := by
  apply SemiconjBy.mul_right
    (shear_shift s (a - 1) (a' - 1) (by simp [mul_sub, sub_mul, h]) i j hij)
  apply SemiconjBy.mul_right (shear_shift s 1 1 (by simp) j i hij.symm)
  apply SemiconjBy.mul_right
    (shear_shift s (b - 1) (b' - 1) (by simp [mul_sub, sub_mul, k]) i j hij)
  exact shear_shift s (-a) (-a') (by simp [h]) j i hij.symm

/- The product of two paths of elementary matrices of size three. -/
private noncomputable def doublePath (a b : R) :=
  diagPath (0 : Fin 3) 2 (by decide) a b * diagPath (1 : Fin 3) 2 (by decide) a b

private theorem double_zero (a b : R) : constantCoeff (doublePath a b).val = 1 := by
  rw [doublePath, Units.val_mul, map_mul, constantCoeff_diagPath, constantCoeff_diagPath, one_mul]

private theorem double_one (a b : R) (hab : a * b = 1) (hba : b * a = 1) :
    evalOne _ (doublePath a b).val = Matrix.diagonal (fun i => if i = 2 then b * b else a) := by
  rw [doublePath, Units.val_mul, map_mul, evalOne_diagPath _ _ _ _ _ hab hba,
    evalOne_diagPath _ _ _ _ _ hab hba, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp

private theorem trace_evalOne {L : R →+ ℤ} (A : R[X]) {n : ℕ} (hn : A.natDegree < n) :
    L (evalOne _ A) = ∑ i ∈ Finset.range n, L (A.coeff i) := by
  rw [evalOne, eval₂RingHom'_apply, eval₂_eq_sum, sum_over_range' _ (by simp) n hn]
  simp

end Paths

private theorem isPolynomialMap_mono {G : Type*} [Group G] {d e : ℕ} {f : G → ℤ} (hde : d ≤ e)
    (hf : IsPolynomialMap d f) : IsPolynomialMap e f := by
  have up (d : ℕ) : ∀ f : G → ℤ, IsPolynomialMap d f → IsPolynomialMap (d + 1) f := by
    induction d with
    | zero => exact fun f hf a => funext fun x => by simp [show f = 0 from hf]
    | succ d ih => exact fun f hf a => ih _ (hf a)
  induction hde with
  | refl => exact hf
  | step _ ih => exact up _ _ ih

section Classes

variable {I : Type*} (σ : Equiv.Perm I)

/- The semidirect product of the free group by `ℤ` that acts through `σ`. -/
private abbrev Bundle :=
  FreeGroup I ⋊[zpowersHom (MulAut (FreeGroup I)) (FreeGroup.freeGroupCongr σ)] Multiplicative ℤ

/- The generator of `ℤ` in the semidirect product. -/
private def tick : Bundle σ := inr (ofAdd (1 : ℤ))

private theorem tick_mul (w : FreeGroup I) :
    tick σ * inl w = inl (FreeGroup.map σ w) * tick σ := by
  ext <;> simp [tick, zpowersHom_apply]

private theorem exists_of_isConj {x y : FreeGroup I}
    (h : IsConj (inl x * tick σ) (inl y * tick σ)) :
    ∃ w, w * x * (FreeGroup.map σ w)⁻¹ = y := by
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  let u : Bundle σ := inl x * tick σ
  let b := g * u ^ (-toAdd g.right)
  have hb : b.right = 1 := by
    have hu : (u ^ (-toAdd g.right)).right = u.right ^ (-toAdd g.right) :=
      map_zpow rightHom u _
    rw [show b = g * u ^ (-toAdd g.right) from rfl, mul_right, hu]
    apply toAdd.injective
    simp [u, tick]
  have he : b = inl b.left := by
    refine SemidirectProduct.ext (by simp) (by simp [hb])
  have hc : b * u * b⁻¹ = g * u * g⁻¹ := by
    have := (Commute.refl u).zpow_left (-toAdd g.right)
    rw [show b = g * u ^ (-toAdd g.right) from rfl, mul_assoc g, this.eq]
    group
  refine ⟨b.left, inl_injective (φ := zpowersHom _ (FreeGroup.freeGroupCongr σ))
    (mul_right_cancel (b := tick σ) ?_)⟩
  rw [← hg, ← hc, he, left_inl, map_mul, map_mul, map_inv]
  have := tick_mul σ b.left⁻¹
  rw [map_inv, map_inv, map_inv] at this
  rw [mul_assoc, ← this]
  simp [u, mul_assoc]

/- The integral group ring of the semidirect product. -/
private abbrev Alg := MonoidAlgebra ℤ (Bundle σ)

/- The inclusion of the free group in the group ring. -/
private noncomputable def fibre : FreeGroup I →* Alg σ := (MonoidAlgebra.of ℤ _).comp inl

/- The scalar matrix given by the generator of `ℤ`. -/
private noncomputable def time : Matrix (Fin 3) (Fin 3) (Alg σ) :=
  Matrix.scalar _ (MonoidAlgebra.of ℤ _ (tick σ))

/- The representation of the free group that sends each generator to a path of matrices from the
identity. -/
private noncomputable def rep : FreeGroup I →* (Matrix (Fin 3) (Fin 3) (Alg σ))[X] :=
  (Units.coeHom _).comp (FreeGroup.lift fun i => doublePath
    (fibre σ (FreeGroup.of i)) (fibre σ (FreeGroup.of i)⁻¹))

private theorem rep_of (i : I) : rep σ (FreeGroup.of i) =
    (doublePath (fibre σ (FreeGroup.of i)) (fibre σ (FreeGroup.of i)⁻¹)).val := by
  simp [rep]

private theorem rep_zero (w : FreeGroup I) : constantCoeff (rep σ w) = 1 := by
  have he : constantCoeff.toMonoidHom.comp (rep σ) = 1 := by
    apply FreeGroup.ext_hom
    intro i
    change constantCoeff (rep σ _) = 1
    rw [rep_of, double_zero]
  exact DFunLike.congr_fun he w

/- The endomorphism that sends each generator to its inverse square. -/
private def inverseSquare (I : Type*) : FreeGroup I →* FreeGroup I :=
  FreeGroup.lift fun i => (FreeGroup.of i)⁻¹ * (FreeGroup.of i)⁻¹

/- The diagonal of the value at `1` of the representation. -/
private noncomputable def finalDiag : FreeGroup I →* (Fin 3 → Alg σ) :=
  MonoidHom.pi fun i => if i = 2 then (fibre σ).comp (inverseSquare I) else fibre σ

private theorem rep_one (w : FreeGroup I) :
    evalOne _ (rep σ w) = Matrix.diagonal (finalDiag σ w) := by
  have he : (evalOne _).toMonoidHom.comp (rep σ) =
      (Matrix.diagonalRingHom _ _).toMonoidHom.comp (finalDiag σ) := by
    apply FreeGroup.ext_hom
    intro i
    change evalOne _ (rep σ (FreeGroup.of i)) = Matrix.diagonal (finalDiag σ (FreeGroup.of i))
    rw [rep_of, double_one _ _ (by rw [← map_mul, mul_inv_cancel, map_one])
      (by rw [← map_mul, inv_mul_cancel, map_one])]
    congr 1
    funext j
    by_cases h : j = 2 <;> simp [h, finalDiag, inverseSquare]
  exact DFunLike.congr_fun he w

private theorem rep_shift (w : FreeGroup I) :
    C (time σ) * rep σ w = rep σ (FreeGroup.map σ w) * C (time σ) := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i =>
    have h (v : FreeGroup I) : MonoidAlgebra.of ℤ _ (tick σ) * fibre σ v =
        fibre σ (FreeGroup.map σ v) * MonoidAlgebra.of ℤ _ (tick σ) := by
      simp only [fibre, MonoidHom.comp_apply, ← map_mul, tick_mul]
    have hu := h (FreeGroup.of i)
    have hv := h (FreeGroup.of i)⁻¹
    rw [map_inv (FreeGroup.map σ), FreeGroup.map.of] at hv
    rw [FreeGroup.map.of] at hu ⊢
    rw [rep_of, rep_of, doublePath, doublePath, Units.val_mul, Units.val_mul]
    exact SemiconjBy.mul_right (path_shift _ _ _ _ _ hu hv _ _ _) (path_shift _ _ _ _ _ hu hv _ _ _)
  | inv_of i ih =>
    rw [map_inv (FreeGroup.map σ)]
    calc
      _ = rep σ (FreeGroup.map σ (FreeGroup.of i))⁻¹ *
          (rep σ (FreeGroup.map σ (FreeGroup.of i)) * C (time σ)) * rep σ (FreeGroup.of i)⁻¹ := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
      _ = _ := by rw [← ih, mul_assoc, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  | mul a b ha hb => rw [map_mul, map_mul, map_mul]; exact SemiconjBy.mul_right ha hb

/- The trace that selects the conjugacy class of `x` times the generator of `ℤ`. -/
private noncomputable def trace (x : FreeGroup I) : Matrix (Fin 3) (Fin 3) (Alg σ) →+ ℤ where
  toFun A := ∑ i, classCoeff (inl x * tick σ) (A i i)
  map_zero' := by simp
  map_add' A B := by simp [Finset.sum_add_distrib]

private theorem trace_mul_comm (x : FreeGroup I) (A B : Matrix (Fin 3) (Fin 3) (Alg σ)) :
    trace σ x (A * B) = trace σ x (B * A) := by
  simp only [trace, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mul_apply, map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => classCoeff_mul_comm _ _ _

open scoped Classical in
private theorem trace_endpoint (x w : FreeGroup I) :
    trace σ x (evalOne _ (rep σ w * C (time σ))) =
      (if IsConj (inl w * tick σ) (inl x * tick σ) then 2 else 0) +
        if IsConj (inl (inverseSquare I w) * tick σ) (inl x * tick σ) then 1 else 0 := by
  rw [map_mul, rep_one, show evalOne _ (C (time σ)) = time σ by
    simp [evalOne, eval₂RingHom'_apply], time, Matrix.scalar_apply, Matrix.diagonal_mul_diagonal]
  simp only [trace, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.sum_univ_three,
    Matrix.diagonal_apply_eq]
  have eq (v : FreeGroup I) :
      fibre σ v * MonoidAlgebra.of ℤ _ (tick σ) = MonoidAlgebra.of ℤ _ (inl v * tick σ) :=
    (map_mul (MonoidAlgebra.of ℤ (Bundle σ)) (inl v) (tick σ)).symm
  have h₀ : finalDiag σ w 0 = fibre σ w := rfl
  have h₁ : finalDiag σ w 1 = fibre σ w := rfl
  have h₂ : finalDiag σ w 2 = fibre σ (inverseSquare I w) := rfl
  rw [h₀, h₁, h₂, eq, eq, classCoeff_of, classCoeff_of]
  split <;> simp

end Classes

end MathlibExt.GroupTheory.TwistedConjugacyClass

open MathlibExt.GroupTheory.TwistedConjugacyClass in
/-- **Polynomial maps separate the twisted conjugacy classes of a permutation of a basis of a free
group.** Let $F$ be the free group on a set $I$, of any cardinality, and let $\bar\sigma$ be the
automorphism of $F$ induced by a permutation $\sigma$ of $I$. Let $x, y \in F$ be such that no
$w \in F$ satisfies $w x \bar\sigma(w)^{-1} = y$. Then there are $d \in \mathbb{N}$ and a map
$f : F \to \mathbb{Z}$, polynomial of degree less than $d$, with $f(w z \bar\sigma(w)^{-1}) = f(z)$
for all $w, z \in F$ and $f(y) < f(x) \le f(y) + 3$. Hence $f(x)$ and $f(y)$ are incongruent modulo
every integer $m \ge 4$. -/
public theorem FreeGroup.exists_isPolynomialMap_twisted {I : Type*} (σ : Equiv.Perm I)
    {x y : FreeGroup I} (h : ∀ w, w * x * (FreeGroup.map σ w)⁻¹ ≠ y) :
    ∃ (d : ℕ) (f : FreeGroup I → ℤ), IsPolynomialMap d f ∧
      (∀ w z, f (w * z * (FreeGroup.map σ w)⁻¹) = f z) ∧ f y < f x ∧ f x ≤ f y + 3 := by
  classical
  let L := trace σ x
  let P (w : FreeGroup I) := rep σ w * C (time σ)
  let n := (P x).natDegree + (P y).natDegree + 1
  refine ⟨n + 1, fun w => ∑ k ∈ Finset.range n, L ((P w).coeff k), ?_, fun w z => ?_, ?_⟩
  · have hs : ∀ m ≤ n,
        IsPolynomialMap (n + 1) fun w => ∑ k ∈ Finset.range m, L ((P w).coeff k) := by
      intro m hm
      induction m with
      | zero => exact isPolynomialMap_mono (Nat.zero_le _) (funext fun _ => by simp)
      | succ m ih =>
        simp only [Finset.sum_range_succ]
        exact (ih (by omega)).add (isPolynomialMap_mono (by omega)
          (isPolynomialMap_coeff (rep σ) (rep_zero σ) L m (C (time σ))))
    exact hs n le_rfl
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hr : P (w * z * (FreeGroup.map σ w)⁻¹) = rep σ w * (rep σ z * C (time σ) * rep σ w⁻¹) := by
      have := rep_shift σ w⁻¹
      rw [_root_.map_inv (FreeGroup.map σ)] at this
      simp only [P, _root_.map_mul, mul_assoc, this]
    rw [hr, trace_coeff_mul_comm (trace_mul_comm σ x), mul_assoc, ← _root_.map_mul,
      inv_mul_cancel, _root_.map_one, mul_one]
  · have hx := trace_evalOne (L := L) (P x) (n := n) (by omega)
    have hy := trace_evalOne (L := L) (P y) (n := n) (by omega)
    have hc : ¬ IsConj (inl y * tick σ) (inl x * tick σ) := fun hc => by
      obtain ⟨w, hw⟩ := exists_of_isConj σ hc.symm
      exact h w hw
    dsimp only
    rw [← hx, ← hy, trace_endpoint, trace_endpoint, ite_eq_right hc,
      ite_eq_left (IsConj.refl _)]
    split_ifs <;> norm_num
