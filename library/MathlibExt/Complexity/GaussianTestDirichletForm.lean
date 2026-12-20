/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.SteinLemma
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open MeasureTheory ProbabilityTheory Finset Function Filter
open scoped BigOperators

/-- **The Gaussian differential generator gives a symmetric gradient pairing.**
On a finite product of standard normal coordinates let $F,G$ be real tests. Along each
coordinate line let $F_i,G_i$ and $F_{ii},G_{ii}$ be their first and second derivatives.
Define $L F=\sum_i(x_i F_i-F_{ii})$ and likewise for $G$. If the three kinds of products
$x_i F_i G$, $F_{ii}G$, $F_i G_i$ and their counterparts with $F,G$ exchanged are integrable,
then the integrals of $(LF)G$, $F(LG)$ and $\sum_i F_i G_i$ agree. This is an identity for
the differential expression; no identification of its semigroup domain is assumed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 11.28, equation (11.4), p. 335; see Proposition 11.26, pp.
334–335, for the differential expression. The book states the identity for C³ generator-domain
functions. Here it is proved for the differential operator under explicit coordinate derivative
and integrability assumptions, not as a characterization of the semigroup domain. -/
theorem gaussian_test_dirichlet_form {n : ℕ} (F G : (Fin n → ℝ) → ℝ)
    (f g ff gg : Fin n → (Fin n → ℝ) → ℝ)
    (dF : ∀ i x t, HasDerivAt (fun s => F (update x i s)) (f i (update x i t)) t)
    (dG : ∀ i x t, HasDerivAt (fun s => G (update x i s)) (g i (update x i t)) t)
    (df : ∀ i x t, HasDerivAt (fun s => f i (update x i s)) (ff i (update x i t)) t)
    (dg : ∀ i x t, HasDerivAt (fun s => g i (update x i s)) (gg i (update x i t)) t) :
    let μ := Measure.pi fun _ : Fin n => gaussianReal 0 1
    let L := fun (v vv : Fin n → (Fin n → ℝ) → ℝ) x => ∑ i, (x i * v i x - vv i x)
    (∀ i, Integrable (fun x => x i * f i x * G x) μ ∧ Integrable (fun x => ff i x * G x) μ ∧
      Integrable (fun x => x i * g i x * F x) μ ∧ Integrable (fun x => gg i x * F x) μ ∧
      Integrable (fun x => f i x * g i x) μ) →
    (∫ x, L f ff x * G x ∂μ) = (∫ x, ∑ i, f i x * g i x ∂μ) ∧
      (∫ x, F x * L g gg x ∂μ) = ∫ x, ∑ i, f i x * g i x ∂μ := by
  intro μ L h
  have side (A : (Fin n → ℝ) → ℝ) (v vv a : Fin n → (Fin n → ℝ) → ℝ)
      (dA : ∀ i x t, HasDerivAt (fun s => A (update x i s)) (a i (update x i t)) t)
      (dv : ∀ i x t, HasDerivAt (fun s => v i (update x i s)) (vv i (update x i t)) t)
      (hint : ∀ i, Integrable (fun x => x i * v i x * A x) μ ∧
        Integrable (fun x => vv i x * A x) μ ∧ Integrable (fun x => v i x * a i x) μ) :
      (∫ x, L v vv x*A x ∂μ) = ∫ x, ∑ i,v i x*a i x ∂μ := by
    have coord i : (∫ x, (x i*v i x-vv i x)*A x ∂μ) = ∫ x,v i x*a i x ∂μ := by
      have eq := integral_sub_mul_pi_gaussianReal (fun _ : Fin n => 0) i
        (h := fun x => v i x*A x) (dh := fun x => vv i x*A x+v i x*a i x)
        (Eventually.of_forall fun x t => (dv i x t).mul (dA i x t))
        ((hint i).2.1.add (hint i).2.2) (by simpa [mul_assoc] using (hint i).1)
      simp only [sub_zero, ← mul_assoc] at eq
      rw [integral_add (hint i).2.1 (hint i).2.2] at eq
      simp_rw [sub_mul]; rw [integral_sub (hint i).1 (hint i).2.1]; linarith
    simp only [L,sum_mul]; rw [integral_finsetSum,integral_finsetSum]
    · exact sum_congr rfl fun i _ => coord i
    · exact fun i _ => (hint i).2.2
    · intro i _; simp_rw [sub_mul]; exact (hint i).1.sub (hint i).2.1
  refine ⟨side G f ff g dG df (fun i => ⟨(h i).1,(h i).2.1,(h i).2.2.2.2⟩),?_⟩
  have right := side F g gg f dF dg (fun i => ⟨(h i).2.2.1,(h i).2.2.2.1,
    by simpa only [mul_comm] using (h i).2.2.2.2⟩)
  simpa only [mul_comm] using right

end MathlibExt.Complexity
