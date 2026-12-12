/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Tactic

/-!
# Projective tangent lines in each affine chart

## References

* J. S. Milne, *Elliptic Curves*, second edition, I, Exercise 1.17.
-/
open scoped BigOperators Matrix LinearAlgebra.Projectivization
namespace MvPolynomial
variable {K : Type*} [Field K]
private noncomputable abbrev grad {n : ℕ} (f : MvPolynomial (Fin n) K) (x : Fin n → K)
    (i : Fin n) :=
  eval x (pderiv i f)

private noncomputable abbrev cov (a : Fin 3 → K) : Module.Dual K (Fin 3 → K) :=
  ∑ i : Fin 3, a i • LinearMap.proj i

private lemma cov_apply (a x : Fin 3 → K) : cov a x = ∑ i, a i * x i := by
  simp [cov, LinearMap.sum_apply]

private lemma cov_inj {a b : Fin 3 → K} (h : cov a = cov b) : a = b := by
  funext i
  have eq := DFunLike.congr_fun h (Pi.single i 1)
  simpa [cov_apply, Pi.single_apply] using eq

private lemma eulerPoint (f : MvPolynomial (Fin 3) K) {n : ℕ} (hf : f.IsHomogeneous n)
    {x : Fin 3 → K} (hx : eval x f = 0) : cov (grad f x) x = 0 := by
  have h := congrArg (eval x) hf.sum_X_mul_pderiv; rw [cov_apply]
  simpa only [map_sum, map_mul, eval_X, map_nsmul, hx, nsmul_zero, grad, mul_comm] using h

private noncomputable abbrev chartVars (i : Fin 3) : Fin 3 → MvPolynomial (Fin 2) K :=
  i.insertNth 1 X

private noncomputable abbrev chartPoly (i : Fin 3) (f : MvPolynomial (Fin 3) K) :=
  bind₁ (chartVars i) f

private lemma derivChart (i : Fin 3) (j : Fin 2) (f : MvPolynomial (Fin 3) K) :
    pderiv j (chartPoly i f) = chartPoly i (pderiv (i.succAbove j) f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [chartPoly]
  | add f g hf hg => simp only [chartPoly, map_add] at *; rw [hf, hg]
  | mul_X f k hf =>
    have v :
      pderiv j (chartVars (K := K) i k) = chartPoly i (pderiv (i.succAbove j) (X k)) := by
      by_cases ki : k = i
      · subst k; simp [chartVars, pderiv_X, chartPoly]
      · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq ki
        by_cases jl : j = l <;> simp [chartVars, pderiv_X, jl, chartPoly]
    simp only [chartPoly, map_mul, bind₁_X_right, pderiv_mul, map_add] at *; rw [hf, v]

private lemma evalChart (i : Fin 3) (x : Fin 2 → K) (f : MvPolynomial (Fin 3) K) :
    eval x (chartPoly i f) = eval (i.insertNth 1 x) f := by
  change aeval x (bind₁ (chartVars i) f) = aeval (i.insertNth 1 x) f; rw [aeval_bind₁]
  apply congrArg (fun (v : Fin 3 → K) => aeval v f); funext k; by_cases h : k = i
  · subst k; simp [chartVars]
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq h; simp [chartVars]

private lemma chartRule (i : Fin 3) (a : Fin 2 → K) (f : MvPolynomial (Fin 3) K) {n : ℕ}
    (hf : f.IsHomogeneous n) (on : eval (i.insertNth 1 a) f = 0) :
    let x := i.insertNth 1 a
    (grad (chartPoly i f) a = 0 ↔ grad f x = 0) ∧
      ∀ b : Fin 2 → K,
        cov (grad f x) (i.insertNth 1 b) = ∑ j, grad (chartPoly i f) a j * (b j - a j) := by
  intro x
  have g (j : Fin 2) : grad (chartPoly i f) a j = grad f x (i.succAbove j) := by
    rw [grad, derivChart, evalChart]
  have split (b : Fin 2 → K) :
    cov (grad f x) (i.insertNth 1 b) = grad f x i + ∑ j, grad (chartPoly i f) a j * b j := by
    rw [cov_apply, Fin.sum_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mul_one, g]
  have eu := eulerPoint f hf on; change cov (grad f x) (i.insertNth 1 a) = 0 at eu
  rw [split] at eu; constructor
  · constructor
    · intro h; funext k; by_cases ki : k = i
      · subst k; simpa [h] using eu
      · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq ki; rw [← g, h]; rfl
    · intro h; funext j; rw [g, h]; rfl
  · intro b; rw [split]; simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]
    linear_combination eu

private lemma chainGrad {n m : ℕ} (f : MvPolynomial (Fin n) K)
    (t : Fin n → MvPolynomial (Fin m) K) (y : Fin m → K) (j : Fin m) :
    grad (bind₁ t f) y j = ∑ i, grad f (fun k => eval y (t k)) i * grad (t i) y j := by
  have ev (h : MvPolynomial (Fin n) K) :
    eval y (bind₁ t h) = eval (fun k => eval y (t k)) h := aeval_bind₁ y t h
  induction f using MvPolynomial.induction_on with
  | C a => simp [grad]
  | add f g hf hg =>
    simp only [grad, map_add] at *
    simp_rw [add_mul, Finset.sum_add_distrib]; rw [hf, hg]
  | mul_X f k hf =>
    simp only [grad, map_mul, bind₁_X_right, pderiv_mul, map_add, eval_X, ev] at *
    rw [hf, Finset.sum_mul]; simp only [pderiv_X, Pi.single_apply]; simp_rw [add_mul]
    rw [Finset.sum_add_distrib]; congr 1
    · apply Finset.sum_congr rfl; intro b hb; ring
    · simp [apply_ite, ite_mul]

private noncomputable abbrev transVars (M : Matrix (Fin 3) (Fin 3) K) (i : Fin 3) :
    MvPolynomial (Fin 3) K :=
  ∑ j, C (M i j) * X j

private lemma transGrad (M : Matrix (Fin 3) (Fin 3) K) (f : MvPolynomial (Fin 3) K)
    (x : Fin 3 → K) :
    grad (bind₁ (transVars M) f) x = Matrix.vecMul (grad f (M.mulVec x)) M := by
  funext j; rw [chainGrad]
  have val (k : Fin 3) : eval x (transVars M k) = M.mulVec x k := by
    simp [transVars, Matrix.mulVec, dotProduct]
  have der (k : Fin 3) : grad (transVars M k) x j = M k j := by
    simp [grad, transVars, pderiv_X, Pi.single_apply, apply_ite]
  simp only [val, der, Matrix.vecMul, dotProduct]

/-- **One projective tangent line in every affine chart.**
At a point of a homogeneous plane curve, the two partial derivatives in an affine chart containing
the point, evaluated at its chart coordinates, both vanish exactly when all three homogeneous
partials vanish. Otherwise the gradient gives a point of the dual projective plane. Its line passes
through the original point and cuts out the ordinary affine tangent in each chart containing the
point. The tangent covector transforms by the inverse coordinate matrix when the point coordinates
are changed. These statements hold even in characteristic dividing the degree.

Source: posed as an exercise in J. S. Milne, [*Elliptic
Curves*](https://www.jmilne.org/math/Books/EC2.pdf), second edition, I, Exercise 1.17, p.
13. The coordinate-change formula is derived here.
-/
public theorem projective_plane_gradient_tangent_in_every_chart {n : ℕ}
    (f : MvPolynomial (Fin 3) K) (hf : f.IsHomogeneous n) (_pos : 0 < n) (x : Fin 3 → K)
    (_hx : x ≠ 0) (on : eval x f = 0) :
    let g {m : ℕ} (F : MvPolynomial (Fin m) K) (z : Fin m → K) (i : Fin m) :=
      eval z (pderiv i F)
    let L (a : Fin 3 → K) : Module.Dual K (Fin 3 → K) := ∑ i, a i • LinearMap.proj i
    (∀ (i : Fin 3),
        x i ≠ 0 →
          let a (j : Fin 2) := (x i)⁻¹ * x (i.succAbove j)
          let F := bind₁ (i.insertNth 1 X) f
          (g F a = 0 ↔ g f x = 0) ∧
            ∀ b : Fin 2 → K,
              L (g f x) (i.insertNth 1 b) = 0 ↔ ∑ j, g F a j * (b j - a j) = 0) ∧
      (g f x ≠ 0 →
          ∃ hL : L (g f x) ≠ 0,
            L (g f x) x = 0 ∧
              ∀ (z : Fin 3 → K) (hz : z ≠ 0),
                Projectivization.mk K z hz = Projectivization.mk K x _hx →
                  ∃ ht : L (g f z) ≠ 0,
                    Projectivization.mk K (L (g f z)) ht =
                      Projectivization.mk K (L (g f x)) hL) ∧
        ∀ M : Matrix (Fin 3) (Fin 3) K,
          IsUnit M.det →
            let t (i : Fin 3) : MvPolynomial (Fin 3) K := ∑ j, C (M⁻¹ i j) * X j
            g (bind₁ t f) (M.mulVec x) = Matrix.vecMul (g f x) M⁻¹ := by
  intro g L
  have scl (c : K) : grad f (c • x) = c ^ (n - 1) • grad f x := by
    funext i
    exact (hf.pderiv (i := i)).eval_smul c x
  have lc (c : K) (v : Fin 3 → K) : cov (c • v) = c • cov v := by
    ext y
    simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  constructor
  · intro i hi a F; let z := (x i)⁻¹ • x
    have zi : i.insertNth 1 a = z :=
      Fin.insertNth_eq_iff.mpr ⟨by dsimp [z]; simp [hi], rfl⟩
    have onz : eval (i.insertNth 1 a) f = 0 := by rw [zi, hf.eval_smul, on, mul_zero]
    obtain ⟨crit, line⟩ := chartRule i a f hf onz; rw [zi, scl] at crit line
    have nz := pow_ne_zero (n - 1) (inv_ne_zero hi); refine ⟨crit.trans ?_, ?_⟩
    · exact smul_eq_zero_iff_right nz
    · intro b; have h := line b; rw [lc, LinearMap.smul_apply, smul_eq_mul] at h
      rw [← h]; exact (mul_eq_zero_iff_left nz).symm
  · constructor
    · intro h
      have v : cov (grad f x) ≠ 0 := by
        intro eq; apply h; apply cov_inj
        simpa [cov] using eq
      refine ⟨v, eulerPoint f hf on, ?_⟩; intro z hz eq
      obtain ⟨c, rfl⟩ := (Projectivization.mk_eq_mk_iff' ..).mp eq
      have nc : c ≠ 0 := fun ce => hz (by simp [ce]); have nz := pow_ne_zero (n - 1) nc
      have he := congrArg cov (scl c); rw [lc] at he
      have nn : cov (grad f (c • x)) ≠ 0 := he.trans_ne ((smul_ne_zero nz v))
      exact ⟨nn, (Projectivization.mk_eq_mk_iff' ..).mpr ⟨c ^ (n - 1), he.symm⟩⟩
    · intro M h t; change grad (bind₁ (transVars M⁻¹) f) (M.mulVec x) = _
      rw [transGrad, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M h, Matrix.one_mulVec]


end MvPolynomial
