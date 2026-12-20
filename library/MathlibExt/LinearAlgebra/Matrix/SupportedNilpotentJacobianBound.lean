/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.Nilpotent.Basic
public import MathlibExt.LinearAlgebra.Matrix.Irreducible
import Mathlib.Algebra.Group.Semiconj.Units
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The entry count required by the supported nilpotent-Jacobian method

At a nilpotent matrix, diagonal conjugation and scalar multiplication leave all nonleading
characteristic coefficients zero. Their tangent directions stay inside the support. Strong
connectivity gives $n$ independent such directions in the kernel. If the derivative on the
supported coordinates is onto, rank–nullity requires at least $2n$ nonzero entries.
-/

open scoped Matrix.Norms.Elementwise

namespace SupportedCharpolyJacobian

/- On irreducible support with at least two vertices, the entries of the diagonal-similarity
and scaling tangent determine its parameter `u`; the scaling coefficient is `u o`. -/
private lemma tangent_injective {n : ℕ} (hn : 2 ≤ n) (N : Matrix (Fin n) (Fin n) ℝ)
    (hirr : MetaMathlibExt.Matrix.IsSupportIrreducible N) (o : Fin n) :
    Function.Injective (fun u : Fin n → ℝ ↦
      (fun i j : Fin n ↦ (u i - u j + u o) * N i j : Matrix (Fin n) (Fin n) ℝ)) := by
  classical
  intro u v huv
  let d (i : Fin n) := u i - v i
  have step (i j : Fin n) (hij : N i j ≠ 0) : d j = d i + d o := by
    have he : (u i - u j + u o) * N i j = (v i - v j + v o) * N i j :=
      congrFun (congrFun huv i) j
    have h := mul_right_cancel₀ hij he
    dsimp [d]
    linarith
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have outgoing (i : Fin n) : ∃ j, N i j ≠ 0 := by
    obtain ⟨k, hk⟩ := exists_ne i
    obtain ⟨a, ha, b, _, hab⟩ := (MetaMathlibExt.Matrix.isSupportIrreducible_iff_cut N).mp hirr
      {j | j ≠ i} ⟨k, hk⟩ ⟨i, fun h ↦ h rfl⟩
    have hai : a = i := not_not.mp ha
    exact ⟨b, hai ▸ hab⟩
  -- The common increment cannot be positive at a maximum or negative at a minimum.
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨o, Finset.mem_univ _⟩
  obtain ⟨a, _, hmax⟩ := Finset.univ.exists_max_image d hne
  obtain ⟨b, _, hmin⟩ := Finset.univ.exists_min_image d hne
  obtain ⟨i, hi⟩ := outgoing a
  obtain ⟨j, hj⟩ := outgoing b
  have ho : d o = 0 := by
    linarith [step a i hi, step b j hj, hmax i (Finset.mem_univ i), hmin j (Finset.mem_univ j)]
  funext i
  suffices hi : d i = 0 from sub_eq_zero.mp hi
  induction hirr o i with
  | refl => exact ho
  | tail _ h ih => rw [step _ _ h.2, ih, ho, add_zero]

/- Exponential diagonal conjugation followed by scalar multiplication preserves nilpotence,
including when the scalar vanishes. -/
private lemma orbit_nil {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ) (hN : IsNilpotent N)
    (u : Fin n → ℝ) (o : Fin n) (t : ℝ) :
    IsNilpotent (R := Matrix (Fin n) (Fin n) ℝ)
      (fun i j : Fin n ↦ ((1 + t * u o) * Real.exp (t * (u i - u j))) * N i j) := by
  let D : (Matrix (Fin n) (Fin n) ℝ)ˣ :=
    { val := Matrix.diagonal fun i ↦ Real.exp (t * u i)
      inv := Matrix.diagonal fun i ↦ Real.exp (-(t * u i))
      val_inv := by simp [Matrix.diagonal_mul_diagonal, ← Real.exp_add]
      inv_val := by simp [Matrix.diagonal_mul_diagonal, ← Real.exp_add] }
  have hconj : IsNilpotent (D.val * N * (D⁻¹).val) := by
    obtain ⟨k, hk⟩ := hN
    exact ⟨k, by rw [D.conj_pow, hk, mul_zero, zero_mul]⟩
  refine Eq.subst (motive := fun M : Matrix (Fin n) (Fin n) ℝ ↦ IsNilpotent M) ?_
    (hconj.smul (1 + t * u o))
  ext i j
  change (1 + t * u o) * ((D.val * N * D.inv) i j) = _
  dsimp only [D]
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_sub, sub_eq_add_neg, Real.exp_add]
  ac_rfl

/- The derivative of the low characteristic coefficients kills the tangent to a nilpotent orbit. -/
private lemma jac_tangent_zero {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) (o : Fin n)
    (horbit : ∀ t : ℝ, IsNilpotent (R := Matrix (Fin n) (Fin n) ℝ) (fun i j ↦
      ((1 + t * u o) * Real.exp (t * (u i - u j))) * N i j)) :
    fderiv ℝ (fun M : Matrix (Fin n) (Fin n) ℝ ↦ fun i : Fin n ↦ M.charpoly.coeff i) N
      (fun i j ↦ (u i - u j + u o) * N i j) = 0 := by
  let C (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) := M.charpoly.coeff i
  let γ (t : ℝ) : Matrix (Fin n) (Fin n) ℝ := fun i j ↦
    ((1 + t * u o) * Real.exp (t * (u i - u j))) * N i j
  change fderiv ℝ C N _ = 0
  by_cases hC : DifferentiableAt ℝ C N
  · have hγ₀ : γ 0 = N := by ext i j; simp [γ]
    have hγ : HasDerivAt γ (fun i j ↦ (u i - u j + u o) * N i j) 0 := by
      apply hasDerivAt_pi.mpr
      intro i
      apply hasDerivAt_pi.mpr
      intro j
      have h₁ := ((hasDerivAt_id' (0 : ℝ)).mul_const (u o)).const_add 1
      have h₂ := ((hasDerivAt_id' (0 : ℝ)).mul_const (u i - u j)).exp
      simpa [γ, add_comm] using (h₁.mul h₂).mul_const (N i j)
    have hzero : C ∘ γ = fun _ ↦ 0 := by
      funext t i
      have hnil : IsNilpotent (γ t) := horbit t
      have hpoly : (γ t).charpoly = Polynomial.X ^ n := by
        simpa using sub_eq_zero.mp (isNilpotent_iff_eq_zero.mp
          (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hnil))
      simp [Function.comp_apply, C, hpoly, Polynomial.coeff_X_pow, i.isLt.ne]
    have hcomp := hC.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hγ₀.symm
    rw [hzero] at hcomp
    exact hcomp.unique (hasDerivAt_const _ _)
  · rw [fderiv_zero_of_not_differentiableAt hC]
    rfl

/- A surjection from the supported coordinates with an injective family of null directions
requires at least as many coordinates as the two dimensions combined. -/
private lemma dimension_bound {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ) (o : Fin n)
    (D : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin n → ℝ))
    (hsur : ∀ y : Fin n → ℝ, ∃ H : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, N i j = 0 → H i j = 0) ∧ D H = y)
    (hinj : Function.Injective (fun u : Fin n → ℝ ↦
      (fun i j : Fin n ↦ (u i - u j + u o) * N i j : Matrix (Fin n) (Fin n) ℝ)))
    (hzero : ∀ u : Fin n → ℝ, D (fun i j ↦ (u i - u j + u o) * N i j) = 0) :
    2 * n ≤ Fintype.card {e : Fin n × Fin n // N e.1 e.2 ≠ 0} := by
  classical
  let E := {e : Fin n × Fin n // N e.1 e.2 ≠ 0}
  let fill (x : E → ℝ) (i j : Fin n) := if h : N i j ≠ 0 then x ⟨(i, j), h⟩ else 0
  let extend : (E → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fill
      map_add' := by
        intro x y
        funext i j
        change fill (x + y) i j = fill x i j + fill y i j
        by_cases h : N i j = 0 <;> simp [fill, h]
      map_smul' := by
        intro a x
        funext i j
        change fill (a • x) i j = a • fill x i j
        by_cases h : N i j = 0 <;> simp [fill, h] }
  have recover (H : Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i j, N i j = 0 → H i j = 0) :
      extend (fun e ↦ H e.val.1 e.val.2) = H := by
    funext i j
    change fill (fun e ↦ H e.val.1 e.val.2) i j = H i j
    by_cases h : N i j = 0
    · simp [fill, h, hH i j h]
    · simp [fill, h]
  let L := D.comp extend
  have hL : Function.Surjective L := by
    intro y
    obtain ⟨H, hH, hDy⟩ := hsur y
    refine ⟨fun e ↦ H e.val.1 e.val.2, ?_⟩
    change D (extend _) = y
    rwa [recover H hH]
  let T : (Fin n → ℝ) →ₗ[ℝ] (E → ℝ) :=
    { toFun := fun u e ↦ (u e.val.1 - u e.val.2 + u o) * N e.val.1 e.val.2
      map_add' := by
        intro u v
        funext e
        simp only [Pi.add_apply]
        ring
      map_smul' := by
        intro a u
        funext e
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hT (u : Fin n → ℝ) :
      extend (T u) = (fun i j ↦ (u i - u j + u o) * N i j) :=
    recover (fun i j ↦ (u i - u j + u o) * N i j) (fun i j h ↦ by simp [h])
  let K := T.codRestrict (LinearMap.ker L) (fun u ↦ by
    change D (extend (T u)) = 0
    rw [hT, hzero])
  have hK : Function.Injective K := by
    intro u v huv
    have huv' : T u = T v := congrArg Subtype.val huv
    exact hinj ((hT u).symm.trans ((congrArg extend huv').trans (hT v)))
  have hdim := LinearMap.finrank_le_finrank_of_injective hK
  have hsum := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hL, finrank_top, Module.finrank_pi, Fintype.card_fin,
    Module.finrank_pi] at hsum
  rw [Module.finrank_pi, Fintype.card_fin] at hdim
  change 2 * n ≤ Fintype.card E
  omega

end SupportedCharpolyJacobian

open SupportedCharpolyJacobian in
/-- **Entry bound for a surjective supported Jacobian at an irreducible nilpotent matrix.**
Let $N$ be a real nilpotent matrix of order $n\ge2$ with strongly connected directed support.
Suppose the derivative of its $n$ nonleading characteristic coefficients is surjective when
only entries that are nonzero in $N$ may vary. Then $N$ has at least $2n$ nonzero entries.

Source: recalled in M. Cavers, J. Fischer and K. N. Vander Meulen, *Spectral Properties of Sign
Patterns*, Electronic Journal of Linear Algebra 36 (2020), 183–197,
[§6, p. 196](https://journals.uwyo.edu/index.php/ela/article/download/5057/5039), for the
nilpotent-Jacobian method, referring there to McDonald and Yielding, reference [18]. The proof
using tangent directions from diagonal similarity and scaling is derived here. -/
public theorem Matrix.two_mul_le_card_support_of_surjective_nilpotent_jacobian {n : ℕ}
    (hn : 2 ≤ n) (N : Matrix (Fin n) (Fin n) ℝ) (hN : IsNilpotent N)
    (hirr : MetaMathlibExt.Matrix.IsSupportIrreducible N)
    (hsur : ∀ y : Fin n → ℝ, ∃ H : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, N i j = 0 → H i j = 0) ∧
      fderiv ℝ (fun M : Matrix (Fin n) (Fin n) ℝ ↦ fun i : Fin n ↦ M.charpoly.coeff i) N H = y) :
    2 * n ≤ Fintype.card {e : Fin n × Fin n // N e.1 e.2 ≠ 0} := by
  let o : Fin n := ⟨0, by omega⟩
  exact dimension_bound N o
    (fderiv ℝ (fun M : Matrix (Fin n) (Fin n) ℝ ↦
      fun i : Fin n ↦ M.charpoly.coeff i) N).toLinearMap
    hsur (tangent_injective hn N hirr o) (fun u ↦ jac_tangent_zero N u o (orbit_nil N hN u o))
