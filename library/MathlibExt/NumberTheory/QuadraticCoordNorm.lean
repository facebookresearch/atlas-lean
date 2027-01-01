/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.RingTheory.Trace.Defs
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.Ring

/-!
# Norm and trace of `a + bθ` in a quadratic field

Let $K$ be a number field of degree $2$ over $\mathbb{Q}$ and let $\theta \in K$ satisfy
$\theta^2 = m$ for an integer $m$ that is not a square. Then $(1, \theta)$ is a
$\mathbb{Q}$-basis of $K$, multiplication by $a + b\theta$ has matrix
$\begin{pmatrix} a & m b \\ b & a \end{pmatrix}$ in it, and so
$N_{K/\mathbb{Q}}(a + b\theta) = a^2 - m b^2$ and $\mathrm{Tr}_{K/\mathbb{Q}}(a + b\theta) = 2a$.
-/

namespace MetaMathlibExt

variable {K : Type*} [Field K] [NumberField K]

private lemma exists_basis_pair (hK : Module.finrank ℚ K = 2) (m : ℤ) (hm : ¬IsSquare m) (θ : K)
    (hθ : θ ^ 2 = m) : ∃ e : Module.Basis (Fin 2) ℚ K, ⇑e = ![(1 : K), θ] := by
  classical
  have ind : LinearIndependent ℚ ![(1:K),θ] := by
    apply LinearIndependent.pair_iff.mpr; intro r s h
    simp only [Algebra.smul_def,mul_one,eq_ratCast] at h
    by_cases hs : s=0
    · subst s; simpa using h
    · exfalso; have hs' : (s:K)≠0 := by exact_mod_cast hs
      have he : θ=(((-r/s:ℚ):K)) := by
        push_cast; apply (eq_div_iff hs').mpr; linear_combination h
      have hh : (-r/s)^2=(m:ℚ) := by
        apply Rat.cast_injective (α := K); push_cast at he ⊢; rw [← he]; exact hθ
      exact hm (Rat.isSquare_intCast_iff.mp ⟨_,by simpa [sq] using hh.symm⟩)
  exact ⟨basisOfLinearIndependentOfCardEqFinrank ind (by simp [hK]),
    coe_basisOfLinearIndependentOfCardEqFinrank ..⟩

private lemma leftMulMatrix_add_mul (e : Module.Basis (Fin 2) ℚ K) {θ : K}
    (he : ⇑e = ![(1 : K), θ]) {m : ℤ} (hθ : θ ^ 2 = m) (a b : ℚ) :
    Algebra.leftMulMatrix e ((a : K) + b * θ) = !![a, m * b; b, a] := by
  let M : Matrix (Fin 2) (Fin 2) ℚ := !![a,m*b;b,a]
  let z := (a:K)+b*θ
  have H (j : Fin 2) : z*e j=(M 0 j) • e 0 + (M 1 j) • e 1 := by
    simp only [he,Algebra.smul_def]; fin_cases j <;> dsimp [M,z] <;> push_cast
    · change ((a:K)+b*θ)*1=(a:K)*1+(b:K)*θ; ring
    · norm_num [eq_ratCast]; linear_combination (b:K)*hθ
  change Algebra.leftMulMatrix e z = M
  ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul,H]; fin_cases i <;> simp [Module.Basis.repr_self]

/-- **Norm in a quadratic field.** Let $K$ be a number field with $[K : \mathbb{Q}] = 2$, let
$m$ be an integer that is not a square in $\mathbb{Z}$, and let $\theta \in K$ with $\theta^2 = m$.
Then for all $a, b \in \mathbb{Q}$ the field norm is $N_{K/\mathbb{Q}}(a + b\theta) = a^2 - m b^2$.

Source: K. Conrad,
[*Factoring in quadratic fields*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/quadraticgrad.pdf),
§2, (2.3). -/
public lemma coord_norm (hK : Module.finrank ℚ K = 2) (m : ℤ) (hm : ¬IsSquare m)
    (θ : K) (hθ : θ ^ 2 = m) (a b : ℚ) :
    Algebra.norm ℚ ((a : K) + b * θ) = a ^ 2 - m * b ^ 2 := by
  obtain ⟨e, he⟩ := exists_basis_pair hK m hm θ hθ
  rw [Algebra.norm_eq_matrix_det e, leftMulMatrix_add_mul e he hθ, Matrix.det_fin_two_of]
  ring

/-- **Trace in a quadratic field.** Let $K$ be a number field with $[K : \mathbb{Q}] = 2$, let
$m$ be an integer that is not a square in $\mathbb{Z}$, and let $\theta \in K$ with $\theta^2 = m$.
Then for all $a, b \in \mathbb{Q}$ the field trace is
$\mathrm{Tr}_{K/\mathbb{Q}}(a + b\theta) = 2a$.

Source: K. Conrad,
[*Factoring in quadratic fields*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/quadraticgrad.pdf),
§2, (2.3). -/
public theorem QuadraticField.trace_add_mul_of_sq_eq (hK : Module.finrank ℚ K = 2) (m : ℤ)
    (hm : ¬IsSquare m) (θ : K) (hθ : θ ^ 2 = m) (a b : ℚ) :
    Algebra.trace ℚ K ((a : K) + b * θ) = 2 * a := by
  obtain ⟨e, he⟩ := exists_basis_pair hK m hm θ hθ
  rw [Algebra.trace_eq_matrix_trace e, leftMulMatrix_add_mul e he hθ,
    Matrix.trace_fin_two_of]
  ring

end MetaMathlibExt
