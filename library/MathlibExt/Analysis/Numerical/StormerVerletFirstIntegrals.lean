/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.StormerVerlet
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First integrals preserved by the Störmer–Verlet method

For `q'' = f q` on `ℝ^d`, the velocity Störmer–Verlet step preserves every linear first integral
`b ⬝ᵥ q + c ⬝ᵥ v` and every quadratic first integral of the mixed form `v ⬝ᵥ (C *ᵥ q + c)`.
On the harmonic oscillator, the matrix of one step in the coordinates `(p, ω q)` is not
orthogonal when the step is nonzero, so the energy is not conserved, and its eigenvalues have
modulus one exactly when `|h ω| ≤ 2`.

## Main results

* `stormerVerlet_firstIntegrals`: the three statements above.

## References

* [E. Hairer, C. Lubich and G. Wanner, *Geometric numerical integration illustrated by the
  Störmer–Verlet method* (§3, Theorem 3.3, Example 3.4 and Theorem 3.5)][hairer2003geometric]
-/

@[expose] public section

open scoped Matrix

namespace MathlibExt.Analysis.Numerical

/-- **First integrals preserved by the Störmer–Verlet method.** Let $h$ be a real step,
zero and negative steps included. For every $d \in \mathbb{N}$, $d = 0$ included, and every map
$f : \mathbb{R}^d \to \mathbb{R}^d$, let $\Phi_h$ be the Störmer–Verlet method for
$\dot q = v$, $\dot v = f(q)$, and write $(\hat q, \hat v) = \Phi_h(q, v)$: with the half kick
$v_{1/2} = v + \tfrac h2 f(q)$, $\hat q = q + h\, v_{1/2}$ and
$\hat v = v_{1/2} + \tfrac h2 f(\hat q)$.

1. **Linear first integrals.** If $b, c \in \mathbb{R}^d$ satisfy
   $b^{\mathsf T} v + c^{\mathsf T} f(q) = 0$ for all $q, v$, the condition for
   $I(q, v) = b^{\mathsf T} q + c^{\mathsf T} v$ to be a first integral, then $b = 0$,
   $c^{\mathsf T} f(q) = 0$ for every $q$, every half kick $v \mapsto v + \tfrac h2 f(q)$
   preserves $c^{\mathsf T} v$, and $I(\hat q, \hat v) = I(q, v)$ for all $q, v$.
2. **Quadratic first integrals of mixed type.** If $C$ is a real $d \times d$ matrix and
   $c \in \mathbb{R}^d$ satisfy $f(q)^{\mathsf T}(Cq + c) + v^{\mathsf T} C v = 0$ for all
   $q, v$, the condition for $I(q, v) = v^{\mathsf T}(Cq + c)$ to be a first integral, then
   $I(\hat q, \hat v) = I(q, v)$ for all $q, v$.
3. **The harmonic oscillator.** Let $\omega > 0$ and apply the method on $\mathbb{R}$ to
   $f(q) = -\omega^2 q$, the equation of the harmonic oscillator with Hamiltonian
   $H(p, q) = \tfrac12 p^2 + \tfrac12 \omega^2 q^2$, whose momentum $p$ is the velocity $v$.
   With $s = h\omega$, the matrix
   $A = \begin{pmatrix} 1 - s^2/2 & -s(1 - s^2/4) \\ s & 1 - s^2/2 \end{pmatrix}$ satisfies
   $(\hat p, \omega \hat q)^{\mathsf T} = A\,(p, \omega q)^{\mathsf T}$ for all $p, q$.
   If $h \ne 0$, then $A^{\mathsf T} A \ne I$, so $A$ is not orthogonal, and
   $H(\hat p, \hat q) \ne H(p, q)$ for some $(p, q)$: the energy is not conserved. For every
   $h$, every complex eigenvalue $\mu$ of $A$ (some nonzero $w \in \mathbb{C}^2$ has
   $A w = \mu w$) has $|\mu| = 1$ if and only if $|h\omega| \le 2$.

Source claims: Theorem 3.5 covers the total angular momentum of an $N$-body system whose pair
forces depend on the distances (Example 3.2, pp. 18–19, and the paragraph before Theorem 3.5,
p. 20). For a Hamiltonian $\tfrac12 p^{\mathsf T} M^{-1} p + U(q)$ with a positive definite mass
matrix $M$, written with $p = Mv$, the first integral that Noether's theorem attaches to a
continuous symmetry of the Lagrangian has the form $p^{\mathsf T}(Bq + b)$ with $MB$
skew-symmetric, so the method preserves all these first integrals (the paragraph after
Theorem 3.5, p. 20, for Hamiltonians of the form (2.8), §2.2, p. 12). Newton already knew
that the method preserves the angular momentum in the Kepler problem, and used this to prove
Kepler's second law (the paragraph before Theorem 3.5, p. 20, and Section 1.3, pp. 4–5, where
the argument is given for variant (B)). Apart from very exceptional cases, the energy is not
constant along the numerical solutions (Section 3, pp. 17–18). In Example 3.4 the matrix of
eigenvectors of $A$ is close to the identity for small $h\omega$, and the norm of its inverse
applied to $(p_n, \omega q_n)$ is conserved (p. 19).

Source: [E. Hairer, C. Lubich and G. Wanner, *Geometric numerical integration illustrated by the
Störmer–Verlet method* (§3, pp. 17–20)][hairer2003geometric]: the definition (3.1) of a first
integral (p. 17); part 1 is Theorem 3.3 with its proof (p. 19), which shows $b = 0$,
$c^{\mathsf T} f = 0$ and the preservation of $c^{\mathsf T} v$; part 2 is Theorem 3.5 (p. 20) in
its velocity form $I(q, v) = v^{\mathsf T}(Cq + c)$, with $C$ a constant square matrix and $c$ a
constant vector, and the theorem's other form $I(p, q) = p^{\mathsf T}(Bq + b)$ for Hamiltonian
systems is not stated here; part 3 is Example 3.4 (p. 19), with the
propagation matrix (3.4), the failure of orthogonality and of energy conservation, and the
characteristic polynomial $\lambda^2 - (2 - h^2\omega^2)\lambda + 1$ whose roots have modulus
one if and only if $|h\omega| \le 2$. The entries of $A$ are derived here from the method; (3.4)
as printed in this edition has $h\omega/2$ in place of $h\omega$ in both off-diagonal
entries, which does not match its characteristic polynomial. The method is the one-step
formulation (1.5), variant (A), of Section 1.2 (p. 3). -/
theorem stormerVerlet_firstIntegrals (h : ℝ) :
    (∀ (d : ℕ) (f : (Fin d → ℝ) → Fin d → ℝ),
      (∀ b c : Fin d → ℝ, (∀ q v, b ⬝ᵥ v + c ⬝ᵥ f q = 0) →
        b = 0 ∧ (∀ q, c ⬝ᵥ f q = 0) ∧
        (∀ q v, c ⬝ᵥ verletHalfVelocity f h q v = c ⬝ᵥ v) ∧
        ∀ q v, let z := stormerVerlet f h (q, v)
          b ⬝ᵥ z.1 + c ⬝ᵥ z.2 = b ⬝ᵥ q + c ⬝ᵥ v) ∧
      ∀ (C : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ),
        (∀ q v, f q ⬝ᵥ (C *ᵥ q + c) + v ⬝ᵥ (C *ᵥ v) = 0) →
        ∀ q v, let z := stormerVerlet f h (q, v)
          z.2 ⬝ᵥ (C *ᵥ z.1 + c) = v ⬝ᵥ (C *ᵥ q + c)) ∧
    ∀ ω : ℝ, 0 < ω →
      let A : Matrix (Fin 2) (Fin 2) ℝ :=
        !![1 - (h * ω) ^ 2 / 2, -(h * ω) * (1 - (h * ω) ^ 2 / 4); h * ω, 1 - (h * ω) ^ 2 / 2]
      let H : ℝ → ℝ → ℝ := fun p q ↦ p ^ 2 / 2 + ω ^ 2 * q ^ 2 / 2
      (∀ q p : ℝ, let z := stormerVerlet (fun x : ℝ ↦ -(ω ^ 2 * x)) h (q, p)
        ![z.2, ω * z.1] = A *ᵥ ![p, ω * q]) ∧
      (h ≠ 0 → Aᵀ * A ≠ 1 ∧ ∃ q p : ℝ, let z := stormerVerlet (fun x : ℝ ↦ -(ω ^ 2 * x)) h (q, p)
        H z.2 z.1 ≠ H p q) ∧
      ((∀ μ : ℂ, (∃ w : Fin 2 → ℂ, w ≠ 0 ∧ A.map (fun x : ℝ ↦ (x : ℂ)) *ᵥ w = μ • w) →
        ‖μ‖ = 1) ↔ |h * ω| ≤ 2) := by
  refine ⟨fun d f ↦ ⟨?_, ?_⟩, fun ω hω ↦ ?_⟩
  · intro b c hI
    have hc : ∀ q, c ⬝ᵥ f q = 0 := fun q ↦ by simpa using hI q 0
    have hb : b = 0 := by
      funext i
      have := hI 0 (Pi.single i 1)
      rw [hc, dotProduct_single] at this
      simpa using this
    have hk : ∀ q v, c ⬝ᵥ verletHalfVelocity f h q v = c ⬝ᵥ v := fun q v ↦ by
      rw [verletHalfVelocity, dotProduct_add, dotProduct_smul, hc, smul_zero, add_zero]
    refine ⟨hb, hc, hk, fun q v ↦ ?_⟩
    simp only [stormerVerlet, hb, zero_dotProduct, zero_add, hk]
  · intro C c hI q v
    simp only [stormerVerlet]
    set vh := verletHalfVelocity f h q v with hvh
    set q₁ := q + h • vh with hq₁
    have e₂ := hI q vh
    have e₃ := hI q₁ vh
    have k₁ : verletHalfVelocity f h q₁ vh ⬝ᵥ (C *ᵥ q₁ + c) =
        vh ⬝ᵥ (C *ᵥ q₁ + c) + h / 2 * (f q₁ ⬝ᵥ (C *ᵥ q₁ + c)) := by
      rw [verletHalfVelocity, add_dotProduct, smul_dotProduct, smul_eq_mul]
    have k₂ : vh ⬝ᵥ (C *ᵥ q₁ + c) = vh ⬝ᵥ (C *ᵥ q + c) + h * (vh ⬝ᵥ (C *ᵥ vh)) := by
      rw [hq₁, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_add,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring
    have k₃ : vh ⬝ᵥ (C *ᵥ q + c) = v ⬝ᵥ (C *ᵥ q + c) + h / 2 * (f q ⬝ᵥ (C *ᵥ q + c)) := by
      rw [hvh, verletHalfVelocity, add_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [k₁, k₂, k₃]
    linear_combination (h / 2) * e₂ + (h / 2) * e₃
  · intro A H
    have hstep : ∀ q p : ℝ, let z := stormerVerlet (fun x : ℝ ↦ -(ω ^ 2 * x)) h (q, p)
        ![z.2, ω * z.1] = A *ᵥ ![p, ω * q] := by
      intro q p
      ext i
      fin_cases i <;>
        simp [A, stormerVerlet, verletHalfVelocity, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two] <;> ring
    refine ⟨hstep, fun hh ↦ ⟨?_, ⟨0, 1, ?_⟩⟩, ?_⟩
    · intro hA
      have h00 := congrFun (congrFun hA 0) 0
      simp only [neg_mul, Matrix.transpose_of, Fin.isValue, Matrix.mul_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Fin.sum_univ_two,
        Matrix.cons_val_one, Matrix.one_apply_eq, A] at h00
      have : 0 < (h * ω) ^ 4 := by positivity
      nlinarith
    · simp only [H, stormerVerlet, verletHalfVelocity, smul_eq_mul]
      intro hE
      have : 0 < (h * ω) ^ 4 := by positivity
      nlinarith
    · constructor
      · intro hall
        by_contra hs2
        have hs4 : 4 < (h * ω) ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (h * ω), not_le.1 hs2]
        set a : ℝ := 1 - (h * ω) ^ 2 / 2 with ha
        have ha1 : a < -1 := by rw [ha]; linarith
        set r := Real.sqrt (a ^ 2 - 1) with hr
        have hr2 : r ^ 2 = a ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
        have hr0 : 0 < r := Real.sqrt_pos.2 (by nlinarith)
        have hrC : (r : ℂ) ^ 2 = (a : ℂ) ^ 2 - 1 := by exact_mod_cast hr2
        have hμ := hall ((a - r : ℝ) : ℂ)
          ⟨![((-(h * ω) * (1 - (h * ω) ^ 2 / 4) : ℝ) : ℂ), ((-r : ℝ) : ℂ)], ?_, ?_⟩
        · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)] at hμ
          linarith
        · intro hw
          have := congrFun hw 1
          simp only [neg_mul, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_sub,
            Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat,
            Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply, neg_eq_zero,
            Complex.ofReal_eq_zero] at this
          exact hr0.ne' (by exact_mod_cast this)
        · ext i
          fin_cases i
          · simp only [Matrix.mulVec, dotProduct, neg_mul, Fin.isValue, Fin.zero_eta,
                Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
                Matrix.cons_val_zero, Fin.sum_univ_two,
                Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_pow,
                Complex.ofReal_mul, Complex.ofReal_ofNat, Matrix.cons_val_one, Complex.ofReal_neg,
                Pi.smul_apply, smul_eq_mul, A]
            push_cast [ha]
            ring
          · simp only [Matrix.mulVec, dotProduct, neg_mul, Fin.isValue, Fin.mk_one,
                Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
                Matrix.cons_val_zero, Fin.sum_univ_two,
                Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_pow,
                Complex.ofReal_mul, Complex.ofReal_ofNat, Matrix.cons_val_one, Complex.ofReal_neg,
                Pi.smul_apply, smul_eq_mul, A]
            push_cast [ha] at hrC ⊢
            linear_combination (-1 : ℂ) * hrC
      · intro hs2
        rintro μ ⟨w, hw, hAw⟩
        have r₀ := congrFun hAw 0
        have r₁ := congrFun hAw 1
        simp only [Matrix.mulVec, dotProduct, neg_mul, Fin.isValue, Matrix.map_apply,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
          Fin.sum_univ_two,
          Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_pow,
          Complex.ofReal_mul, Complex.ofReal_ofNat, Matrix.cons_val_one, Complex.ofReal_neg,
          Pi.smul_apply, smul_eq_mul, A] at r₀ r₁
        set a : ℂ := 1 - ((h : ℂ) * ω) ^ 2 / 2 with ha
        set b : ℂ := -((h : ℂ) * ω) * (1 - ((h : ℂ) * ω) ^ 2 / 4) with hb
        set s : ℂ := (h : ℂ) * ω with hs
        have e₀ : ((μ - a) ^ 2 - b * s) * w 0 = 0 := by
          linear_combination (-(μ - a)) * r₀ + (-b) * r₁
        have e₁ : ((μ - a) ^ 2 - b * s) * w 1 = 0 := by
          linear_combination (-s) * r₀ + (-(μ - a)) * r₁
        have hq : (μ - a) ^ 2 - b * s = 0 := by
          by_contra hne
          apply hw
          ext i
          fin_cases i
          · simpa [hne] using e₀
          · simpa [hne] using e₁
        set t : ℝ := 1 - (h * ω) ^ 2 / 2 with ht
        have hq' : μ * μ - 2 * (t : ℂ) * μ + 1 = 0 := by
          rw [ht]; push_cast; linear_combination hq
        have hre := congrArg Complex.re hq'
        have him := congrArg Complex.im hq'
        simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat,
          Complex.ofReal_re, Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero,
          Complex.mul_im, zero_mul, add_zero, Complex.one_re, Complex.zero_re, Complex.add_im,
          Complex.sub_im,
          Complex.one_im, Complex.zero_im] at hre him
        have ht1 : t ^ 2 ≤ 1 := by
          have : (h * ω) ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith [abs_nonneg (h * ω)]
          rw [ht]; nlinarith [sq_nonneg (h * ω)]
        have hn : μ.re * μ.re + μ.im * μ.im = 1 := by
          have hy : μ.im * (μ.re - t) = 0 := by linarith
          rcases mul_eq_zero.1 hy with hy | hy
          · rw [hy] at hre ⊢
            nlinarith [sq_nonneg (μ.re - t)]
          · have : μ.re = t := by linarith
            rw [this] at hre ⊢
            nlinarith
        have h2 : ‖μ‖ ^ 2 = 1 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hn]
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg μ) two_ne_zero).1 h2

end MathlibExt.Analysis.Numerical
