/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Eigenmodes of the right isosceles triangular membrane

On the triangle $0 < y < x < \pi$, write $S_{pq}(x,y) = \sin(px)\sin(qy)$ for positive
integers $p, q$. Combining $S_{pq}$ and $S_{qp}$ produces Dirichlet modes $S_{pq} - S_{qp}$
(for $p \ne q$) and mixed Dirichlet–Neumann modes $S_{pq} + S_{qp}$ (allowing $p = q$, with
Dirichlet data on $y = 0$ and $x = \pi$ and Neumann data only on the diagonal $x = y$) for
the negative Laplacian $-\Delta = -\partial_x^2 - \partial_y^2$ with eigenvalue $p^2 + q^2$.

## Main results

* `MathlibExt.Analysis.PDE.TriangularMembraneModes.triangularMembrane_modes`: each admissible
  mode satisfies the eigenvalue equation, the boundary conditions along $y = 0$, $x = \pi$,
  and $x = y$, and is nonzero at some interior point; every finite real linear combination of
  admissible modes sharing a boundary condition and eigenvalue also solves the PDE and boundary
  conditions.

## References

* [V. Ivrii, *Partial Differential Equations* (§13.3.2, Example 13.3.1, (13.3.1),
  p. 373, and Example 13.3.2(a)–(b), p. 379)][ivrii2021pde]
-/

public section

namespace MathlibExt.Analysis.PDE.TriangularMembraneModes

open Real

private noncomputable def prodFn (p q : ℕ) (x y : ℝ) : ℝ :=
  sin (p * x) * sin (q * y)

private noncomputable def prodFnX (p q : ℕ) (x y : ℝ) : ℝ :=
  p * cos (p * x) * sin (q * y)

private noncomputable def prodFnXX (p q : ℕ) (x y : ℝ) : ℝ :=
  -((p : ℝ) ^ 2) * prodFn p q x y

private noncomputable def prodFnY (p q : ℕ) (x y : ℝ) : ℝ :=
  sin (p * x) * (q * cos (q * y))

private noncomputable def prodFnYY (p q : ℕ) (x y : ℝ) : ℝ :=
  -((q : ℝ) ^ 2) * prodFn p q x y

private lemma hasDerivAt_sin_nat_mul (p : ℕ) (x : ℝ) :
    HasDerivAt (fun s => sin (p * s)) (p * cos (p * x)) x := by
  have h := (Real.hasDerivAt_sin ((p : ℝ) * x)).comp x ((hasDerivAt_id x).const_mul (p : ℝ))
  have h' : HasDerivAt (fun s => sin ((p : ℝ) * s)) (cos ((p : ℝ) * x) * ((p : ℝ) * 1)) x := h
  convert h' using 1
  ring

private lemma hasDerivAt_cos_nat_mul (p : ℕ) (x : ℝ) :
    HasDerivAt (fun s => cos (p * s)) (-(p * sin (p * x))) x := by
  have h := (Real.hasDerivAt_cos ((p : ℝ) * x)).comp x ((hasDerivAt_id x).const_mul (p : ℝ))
  have h' : HasDerivAt (fun s => cos ((p : ℝ) * s)) (-sin ((p : ℝ) * x) * ((p : ℝ) * 1)) x := h
  convert h' using 1
  ring

private lemma hasDerivAt_prodFn_x (p q : ℕ) (x y : ℝ) :
    HasDerivAt (fun s => prodFn p q s y) (prodFnX p q x y) x :=
  (hasDerivAt_sin_nat_mul p x).mul_const (sin (q * y))

private lemma hasDerivAt_prodFnX_x (p q : ℕ) (x y : ℝ) :
    HasDerivAt (fun s => prodFnX p q s y) (prodFnXX p q x y) x := by
  have h := ((hasDerivAt_cos_nat_mul p x).const_mul (p : ℝ)).mul_const (sin (q * y))
  have heq : prodFnXX p q x y = (p : ℝ) * -(p * sin (p * x)) * sin (q * y) := by
    simp only [prodFnXX, prodFn]
    ring
  rw [heq]
  exact h

private lemma hasDerivAt_prodFn_y (p q : ℕ) (x y : ℝ) :
    HasDerivAt (fun s => prodFn p q x s) (prodFnY p q x y) y :=
  (hasDerivAt_sin_nat_mul q y).const_mul (sin (p * x))

private lemma hasDerivAt_prodFnY_y (p q : ℕ) (x y : ℝ) :
    HasDerivAt (fun s => prodFnY p q x s) (prodFnYY p q x y) y := by
  have h := ((hasDerivAt_cos_nat_mul q y).const_mul (q : ℝ)).const_mul (sin (p * x))
  have heq : prodFnYY p q x y = sin (p * x) * ((q : ℝ) * -(q * sin (q * y))) := by
    simp only [prodFnYY, prodFn]
    ring
  rw [heq]
  exact h

private noncomputable def modeFn (neumann : Bool) (p q : ℕ) (x y : ℝ) : ℝ :=
  if neumann then prodFn p q x y + prodFn q p x y
  else prodFn p q x y - prodFn q p x y

private noncomputable def modeFnX (neumann : Bool) (p q : ℕ) (x y : ℝ) : ℝ :=
  if neumann then prodFnX p q x y + prodFnX q p x y
  else prodFnX p q x y - prodFnX q p x y

private noncomputable def modeFnXX (neumann : Bool) (p q : ℕ) (x y : ℝ) : ℝ :=
  if neumann then prodFnXX p q x y + prodFnXX q p x y
  else prodFnXX p q x y - prodFnXX q p x y

private noncomputable def modeFnY (neumann : Bool) (p q : ℕ) (x y : ℝ) : ℝ :=
  if neumann then prodFnY p q x y + prodFnY q p x y
  else prodFnY p q x y - prodFnY q p x y

private noncomputable def modeFnYY (neumann : Bool) (p q : ℕ) (x y : ℝ) : ℝ :=
  if neumann then prodFnYY p q x y + prodFnYY q p x y
  else prodFnYY p q x y - prodFnYY q p x y

private lemma hasDerivAt_modeFn_x (neumann : Bool) (p q : ℕ) (x y : ℝ) :
    HasDerivAt (fun s => modeFn neumann p q s y) (modeFnX neumann p q x y) x := by
  cases neumann
  · exact (hasDerivAt_prodFn_x p q x y).sub (hasDerivAt_prodFn_x q p x y)
  · exact (hasDerivAt_prodFn_x p q x y).add (hasDerivAt_prodFn_x q p x y)

private lemma hasDerivAt_modeFnX_x (neumann : Bool) (p q : ℕ) (x y : ℝ) :
    HasDerivAt (fun s => modeFnX neumann p q s y) (modeFnXX neumann p q x y) x := by
  cases neumann
  · exact (hasDerivAt_prodFnX_x p q x y).sub (hasDerivAt_prodFnX_x q p x y)
  · exact (hasDerivAt_prodFnX_x p q x y).add (hasDerivAt_prodFnX_x q p x y)

private lemma hasDerivAt_modeFn_y (neumann : Bool) (p q : ℕ) (x y : ℝ) :
    HasDerivAt (fun s => modeFn neumann p q x s) (modeFnY neumann p q x y) y := by
  cases neumann
  · exact (hasDerivAt_prodFn_y p q x y).sub (hasDerivAt_prodFn_y q p x y)
  · exact (hasDerivAt_prodFn_y p q x y).add (hasDerivAt_prodFn_y q p x y)

private lemma hasDerivAt_modeFnY_y (neumann : Bool) (p q : ℕ) (x y : ℝ) :
    HasDerivAt (fun s => modeFnY neumann p q x s) (modeFnYY neumann p q x y) y := by
  cases neumann
  · exact (hasDerivAt_prodFnY_y p q x y).sub (hasDerivAt_prodFnY_y q p x y)
  · exact (hasDerivAt_prodFnY_y p q x y).add (hasDerivAt_prodFnY_y q p x y)

private lemma modeFn_neg_laplacian (neumann : Bool) (p q : ℕ) (x y : ℝ) :
    -(modeFnXX neumann p q x y + modeFnYY neumann p q x y) =
      ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * modeFn neumann p q x y := by
  cases neumann <;> simp [modeFn, modeFnXX, modeFnYY, prodFnXX, prodFnYY] <;> ring

private lemma modeFn_boundary_zero_pi (neumann : Bool) (p q : ℕ) (r : ℝ) :
    modeFn neumann p q r 0 = 0 ∧ modeFn neumann p q π r = 0 := by
  cases neumann <;>
    simp [modeFn, prodFn, Real.sin_nat_mul_pi]

private lemma modeFn_diagonal_neumann_hasDerivAt (p q : ℕ) (r : ℝ) :
    HasDerivAt (fun t => modeFn true p q (r - t / √2) (r + t / √2)) 0 0 := by
  set f : ℝ → ℝ := fun t => modeFn true p q (r - t / √2) (r + t / √2)
  have hsub : HasDerivAt (fun t : ℝ => r - t / √2) (-(1 / √2)) 0 := by
    simpa [neg_div] using ((hasDerivAt_id (0 : ℝ)).div_const √2).const_sub r
  have hadd : HasDerivAt (fun t : ℝ => r + t / √2) (1 / √2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).div_const √2).const_add r
  have hd_prod (a b : ℕ) :
      DifferentiableAt ℝ (fun t => sin (a * (r - t / √2)) * sin (b * (r + t / √2))) 0 := by
    have h1 := (Real.hasDerivAt_sin ((a : ℝ) * (r - 0 / √2))).comp 0 (hsub.const_mul (a : ℝ))
    have h2 := (Real.hasDerivAt_sin ((b : ℝ) * (r + 0 / √2))).comp 0 (hadd.const_mul (b : ℝ))
    exact (h1.mul h2).differentiableAt
  have hf_diff : DifferentiableAt ℝ f 0 := (hd_prod p q).add (hd_prod q p)
  have hf_deriv : HasDerivAt f (deriv f 0) 0 := hf_diff.hasDerivAt
  have heven : (fun t => f (-t)) = f := by
    funext t
    simp only [f, modeFn, prodFn, ↓reduceIte, neg_div, sub_neg_eq_add, ← sub_eq_add_neg]
    ring
  have hf_neg : HasDerivAt f (-deriv f 0) 0 := by
    have h := (show HasDerivAt f (deriv f 0) (-(0 : ℝ)) by simpa using hf_deriv).comp
      (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    change HasDerivAt (fun t => f (-t)) (deriv f 0 * -1) 0 at h
    rw [heven] at h
    simpa using h
  have hzero : deriv f 0 = 0 := by
    have heq := hf_deriv.unique hf_neg
    linarith
  rwa [hzero] at hf_deriv

private lemma solves_sum (neumann : Bool) (μ : ℝ) (s : Finset (ℕ × ℕ))
    (c : ℕ × ℕ → ℝ) (hμ : ∀ i ∈ s, ((i.1 : ℝ) ^ 2 + (i.2 : ℝ) ^ 2) = μ) :
    let u (x y : ℝ) := ∑ i ∈ s, c i * modeFn neumann i.1 i.2 x y
    (∀ x y : ℝ, 0 < y → y < x → x < π →
      ∃ a b : ℝ, HasDerivAt (deriv fun t => u t y) a x ∧
        HasDerivAt (deriv (u x)) b y ∧ -(a + b) = μ * u x y) ∧
    (∀ r ∈ Set.Icc (0 : ℝ) π, u r 0 = 0 ∧ u π r = 0) ∧
    (∀ r ∈ Set.Ioo (0 : ℝ) π,
      if neumann then HasDerivAt (fun t => u (r - t / √2) (r + t / √2)) 0 0
      else u r r = 0) := by
  intro u
  refine ⟨?_, ?_, ?_⟩
  · intro x y _ _ _
    have hdx_all : ∀ t : ℝ, HasDerivAt (fun z => u z y)
        (∑ i ∈ s, c i * modeFnX neumann i.1 i.2 t y) t := fun t =>
      HasDerivAt.fun_sum fun i _ => (hasDerivAt_modeFn_x neumann i.1 i.2 t y).const_mul (c i)
    have hdx_eq : (deriv fun z => u z y) =
        fun t => ∑ i ∈ s, c i * modeFnX neumann i.1 i.2 t y :=
      funext fun t => (hdx_all t).deriv
    have hdy_all : ∀ t : ℝ, HasDerivAt (u x)
        (∑ i ∈ s, c i * modeFnY neumann i.1 i.2 x t) t := fun t =>
      HasDerivAt.fun_sum fun i _ => (hasDerivAt_modeFn_y neumann i.1 i.2 x t).const_mul (c i)
    have hdy_eq : deriv (u x) =
        fun t => ∑ i ∈ s, c i * modeFnY neumann i.1 i.2 x t :=
      funext fun t => (hdy_all t).deriv
    refine ⟨∑ i ∈ s, c i * modeFnXX neumann i.1 i.2 x y,
      ∑ i ∈ s, c i * modeFnYY neumann i.1 i.2 x y, ?_, ?_, ?_⟩
    · rw [hdx_eq]
      exact HasDerivAt.fun_sum fun i _ =>
        (hasDerivAt_modeFnX_x neumann i.1 i.2 x y).const_mul (c i)
    · rw [hdy_eq]
      exact HasDerivAt.fun_sum fun i _ =>
        (hasDerivAt_modeFnY_y neumann i.1 i.2 x y).const_mul (c i)
    · calc
        -(∑ i ∈ s, c i * modeFnXX neumann i.1 i.2 x y +
            ∑ i ∈ s, c i * modeFnYY neumann i.1 i.2 x y)
            = ∑ i ∈ s, c i * (-(modeFnXX neumann i.1 i.2 x y +
                modeFnYY neumann i.1 i.2 x y)) := by
              rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              ring
        _ = ∑ i ∈ s, c i * (μ * modeFn neumann i.1 i.2 x y) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [modeFn_neg_laplacian, hμ i hi]
        _ = μ * u x y := by
              simp only [u, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              ring
  · intro r _
    refine ⟨?_, ?_⟩
    · simp only [u]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [(modeFn_boundary_zero_pi neumann i.1 i.2 r).1, mul_zero]
    · simp only [u]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [(modeFn_boundary_zero_pi neumann i.1 i.2 r).2, mul_zero]
  · intro r _
    cases neumann
    · simp only [Bool.false_eq_true, ↓reduceIte, u]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [modeFn, prodFn, mul_comm]
    · simp only [↓reduceIte, u]
      have h := HasDerivAt.fun_sum fun i (_ : i ∈ s) =>
        (modeFn_diagonal_neumann_hasDerivAt i.1 i.2 r).const_mul (c i)
      simpa using h

private lemma modeFn_exists_nonzero (neumann : Bool) (p q : ℕ)
    (hp : 0 < p) (hq : 0 < q) (hne : neumann = false → p ≠ q) :
    ∃ x y : ℝ, 0 < y ∧ y < x ∧ x < π ∧ modeFn neumann p q x y ≠ 0 := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  cases neumann
  · rcases lt_or_gt_of_ne (hne rfl) with hlt | hgt
    · have hlt' : (p : ℝ) < q := by exact_mod_cast hlt
      have hq_ge : (2 : ℝ) ≤ q := by
        have : 2 ≤ q := by omega
        exact_mod_cast this
      refine ⟨π / q, π / (2 * q), ?_, ?_, ?_, ?_⟩
      · positivity
      · have hpi := Real.pi_pos
        rw [div_lt_div_iff₀ (by positivity) hq_pos]
        nlinarith
      · have hpi := Real.pi_pos
        rw [div_lt_iff₀ hq_pos]
        nlinarith
      · have hsin_qx : sin ((q : ℝ) * (π / q)) = 0 := by
          rw [mul_div_cancel₀ _ hq_pos.ne', Real.sin_pi]
        have hsin_qy : sin ((q : ℝ) * (π / (2 * q))) = 1 := by
          have : (q : ℝ) * (π / (2 * q)) = π / 2 := by field_simp
          rw [this, Real.sin_pi_div_two]
        have hsin_px_pos : 0 < sin ((p : ℝ) * (π / q)) :=
          Real.sin_pos_of_pos_of_lt_pi (by positivity)
            (by rw [mul_div_assoc']; rw [div_lt_iff₀ hq_pos]; nlinarith [Real.pi_pos])
        simp only [modeFn, Bool.false_eq_true, ↓reduceIte, prodFn, hsin_qx, hsin_qy,
          mul_one, zero_mul, sub_zero]
        exact hsin_px_pos.ne'
    · have hgt' : (q : ℝ) < p := by exact_mod_cast hgt
      have hp_ge : (2 : ℝ) ≤ p := by
        have : 2 ≤ p := by omega
        exact_mod_cast this
      refine ⟨π / p, π / (2 * p), ?_, ?_, ?_, ?_⟩
      · positivity
      · have hpi := Real.pi_pos
        rw [div_lt_div_iff₀ (by positivity) hp_pos]
        nlinarith
      · have hpi := Real.pi_pos
        rw [div_lt_iff₀ hp_pos]
        nlinarith
      · have hsin_px : sin ((p : ℝ) * (π / p)) = 0 := by
          rw [mul_div_cancel₀ _ hp_pos.ne', Real.sin_pi]
        have hsin_py : sin ((p : ℝ) * (π / (2 * p))) = 1 := by
          have : (p : ℝ) * (π / (2 * p)) = π / 2 := by field_simp
          rw [this, Real.sin_pi_div_two]
        have hsin_qx_pos : 0 < sin ((q : ℝ) * (π / p)) :=
          Real.sin_pos_of_pos_of_lt_pi (by positivity)
            (by rw [mul_div_assoc']; rw [div_lt_iff₀ hp_pos]; nlinarith [Real.pi_pos])
        simp only [modeFn, Bool.false_eq_true, ↓reduceIte, prodFn, hsin_px, hsin_py,
          mul_one, zero_mul, zero_sub, neg_ne_zero]
        exact hsin_qx_pos.ne'
  · set m : ℝ := max (p : ℝ) (q : ℝ)
    have hp_le : (p : ℝ) ≤ m := le_max_left _ _
    have hq_le : (q : ℝ) ≤ m := le_max_right _ _
    have hm_ge : (1 : ℝ) ≤ m := le_trans (by exact_mod_cast hp) hp_le
    have hm_pos : 0 < m := by linarith
    refine ⟨π / (2 * m), π / (4 * m), ?_, ?_, ?_, ?_⟩
    · positivity
    · have hpi := Real.pi_pos
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · have hpi := Real.pi_pos
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    · have hsin_pos (k : ℕ) (hk : 0 < k) (hkm : (k : ℝ) ≤ m) (d : ℝ) (hd : 1 < d) :
          0 < sin ((k : ℝ) * (π / (d * m))) := by
        have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
        refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        have hkdm : (k : ℝ) < d * m := by nlinarith
        nlinarith [Real.pi_pos]
      have h1 := hsin_pos p hp hp_le 2 (by norm_num)
      have h2 := hsin_pos q hq hq_le 4 (by norm_num)
      have h3 := hsin_pos q hq hq_le 2 (by norm_num)
      have h4 := hsin_pos p hp hp_le 4 (by norm_num)
      have hpos : 0 < modeFn true p q (π / (2 * m)) (π / (4 * m)) := by
        simp only [modeFn, ↓reduceIte, prodFn]
        positivity
      exact hpos.ne'

/-- On the triangle $0 < y < x < \pi$, write $S_{pq}(x,y)=\sin(px)\sin(qy)$ for positive
integers $p,q$. Both types of mode vanish along $y=0$ and $x=\pi$. The choice of boundary
condition on the diagonal determines the sign.

* For Dirichlet data ($\mathrm{neumann}=\mathrm{false}$), take $S_{pq}-S_{qp}$ with $p\ne q$.
  This difference vanishes on the diagonal.
* For Neumann data ($\mathrm{neumann}=\mathrm{true}$), take $S_{pq}+S_{qp}$, allowing $p=q$.
  Its derivative in the outward unit normal direction $(-1,1)/\sqrt{2}$ vanishes there.

Each such mode takes a nonzero value at some interior point and satisfies
$-\Delta u=(p^2+q^2)u$. Any finite real linear combination with the same boundary
condition and a common eigenvalue satisfies that equation and the same boundary conditions.
Unless it vanishes identically on the triangle, it is again an eigenfunction.

Source: [V. Ivrii, *Partial Differential Equations* (§13.3.2, Example 13.3.1, (13.3.1),
p. 373, and Example 13.3.2(a)–(b), p. 379)][ivrii2021pde]. -/
theorem triangularMembrane_modes (neumann : Bool) :
    let admissible (p q : ℕ) := 0 < p ∧ 0 < q ∧ (neumann = false → p ≠ q)
    let product (p q : ℕ) (x y : ℝ) := sin (p * x) * sin (q * y)
    let mode (p q : ℕ) (x y : ℝ) :=
      if neumann then product p q x y + product q p x y
      else product p q x y - product q p x y
    let eigenvalue (p q : ℕ) := (p : ℝ) ^ 2 + (q : ℝ) ^ 2
    let solves (μ : ℝ) (u : ℝ → ℝ → ℝ) :=
      (∀ x y : ℝ, 0 < y → y < x → x < π →
        ∃ a b : ℝ, HasDerivAt (deriv fun s => u s y) a x ∧
          HasDerivAt (deriv (u x)) b y ∧ -(a + b) = μ * u x y) ∧
      (∀ r ∈ Set.Icc (0 : ℝ) π, u r 0 = 0 ∧ u π r = 0) ∧
      (∀ r ∈ Set.Ioo (0 : ℝ) π,
        if neumann then HasDerivAt (fun t => u (r - t / √2) (r + t / √2)) 0 0
        else u r r = 0)
    (∀ p q : ℕ, admissible p q →
      solves (eigenvalue p q) (mode p q) ∧
        ∃ x y : ℝ, 0 < y ∧ y < x ∧ x < π ∧ mode p q x y ≠ 0) ∧
    (∀ (μ : ℝ) (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ),
      (∀ i ∈ s, admissible i.1 i.2 ∧ eigenvalue i.1 i.2 = μ) →
      solves μ (fun x y => ∑ i ∈ s, c i * mode i.1 i.2 x y)) := by
  refine ⟨?_, ?_⟩
  · intro p q ⟨hp, hq, hne⟩
    refine ⟨?_, modeFn_exists_nonzero neumann p q hp hq hne⟩
    simpa [modeFn, prodFn] using
      solves_sum neumann ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) {(p, q)} (fun _ => 1)
        (by intro i hi; simp only [Finset.mem_singleton] at hi; rw [hi])
  · intro μ s c hμ
    exact solves_sum neumann μ s c (fun i hi => (hμ i hi).2)

end MathlibExt.Analysis.PDE.TriangularMembraneModes
