/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.GaussNorm
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Algebra.Polynomial.EraseLead
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Sharp Gauss norm estimates for polynomial division

## References

* K. Buzzard, [*L-functions*, Sheet 2](https://www.ma.imperial.ac.uk/~buzzard/maths/teaching/08Aut/Tate/exsht2.pdf),
  problem 3, p. 1.
-/

namespace MetaMathlibExt
open Polynomial
private lemma bound {F : Type*} [Field F] (v : AbsoluteValue F ℝ) (hv : IsNonarchimedean v)
    (g r : F[X]) (hle : r.degree < g.degree) (hG : g.gaussNorm v 1 = v g.leadingCoeff)
    (q : F[X]) : let G := gaussNorm v 1
      G q*G g ≤ G (q*g+r) ∧ G r ≤ G (q*g+r) := by
  let G := gaussNorm v 1
  have tri := isNonarchimedean_gaussNorm v hv (zero_le_one' ℝ)
  let : IsAbsoluteValue G := gaussNorm_isAbsoluteValue hv zero_lt_one
  induction q using degree_lt_wf.induction with
  | h q ih =>
    change G q*G g ≤ G (q*g+r) ∧ G r ≤ G (q*g+r)
    by_cases hq : q=0; · subst q; simp [G,gaussNorm_nonneg v _ (zero_le_one' ℝ)]
    let t := monomial q.natDegree q.leadingCoeff
    have H : q.eraseLead+t=q := q.eraseLead_add_monomial_natDegree_leadingCoeff
    have hg : 0 ≤ G g := gaussNorm_nonneg _ _ zero_le_one
    have hl : r.degree < (q*g).degree := by
      rw [mul_comm q]; exact hle.trans_le (degree_le_mul_left _ hq)
    have h1 : G t*G g ≤ G (q*g+r) := by
      change (monomial _ _).gaussNorm v 1*g.gaussNorm v 1 ≤ _
      rw [gaussNorm_monomial,one_pow,mul_one,hG,← map_mul,← leadingCoeff_mul,
        ← leadingCoeff_add_of_degree_lt' hl]
      simpa only [one_pow,mul_one,coeff_natDegree,G] using
        (q*g+r).le_gaussNorm v (zero_le_one' ℝ) (q*g+r).natDegree
    have h2 : G (q.eraseLead*g+r) ≤ G (q*g+r) := by
      have he : q.eraseLead*g+r = (q*g+r)+ -(t*g) := by nth_rw 2 [← H]; ring
      rw [he]; apply (tri _ _).trans; apply max_le le_rfl
      change G (-(t*g)) ≤ _; rw [IsAbsoluteValue.abv_neg G]
      change gaussNorm v 1 (t*g) ≤ _; rw [gaussNorm_mul hv zero_lt_one]; exact h1
    obtain ⟨hq',hr'⟩ := ih q.eraseLead (degree_eraseLead_lt hq)
    refine ⟨?_,hr'.trans h2⟩
    calc G q*G g = G (q.eraseLead+t)*G g := by rw [H]
         _ ≤ max (G q.eraseLead) (G t)*G g := mul_le_mul_of_nonneg_right (tri _ _) hg
         _ ≤ _ := by rw [max_mul_of_nonneg _ _ hg]; exact max_le (hq'.trans h2) h1

/-- **Gauss norm bounds for quotient and remainder.**
Let $F$ be a field with a nonarchimedean real absolute value $v$. Write $G(f)$ for the
maximum of the absolute values of the coefficients of $f\in F[X]$, with $G(0)=0$. If $g$
is nonzero and its leading coefficient attains $G(g)$, Euclidean division of any $f$ by $g$
gives a quotient $q$ and remainder $r$ satisfying $G(q)G(g)\le G(f)$ and $G(r)\le G(f)$.

Source: posed as an exercise in K. Buzzard, [*L-functions*, Sheet 2](https://www.ma.imperial.ac.uk/~buzzard/maths/teaching/08Aut/Tate/exsht2.pdf),
problem 3, p. 1. -/
public theorem gauss_norm_division_bounds {F : Type*} [Field F] (v : AbsoluteValue F ℝ)
    (hv : IsNonarchimedean v) (f g : F[X]) (hg : g ≠ 0) (hm : g.gaussNorm v 1 = v g.leadingCoeff) :
    let G := gaussNorm v 1
    G (f/g)*G g ≤ G f ∧ G (f%g) ≤ G f := by
  simpa only [EuclideanDomain.div_add_mod'] using bound v hv g (f%g) (degree_mod_lt f hg) hm (f/g)

/-- **Both Gauss bounds are attained over the three-adic field.**
Over $\mathbb Q_3$, dividing $X^3$ by $g=3X^2+3$ has quotient $q=X/3$ and remainder $r=-X$.
For the coefficient Gauss norm $G$ at radius one, $G(q)=3$, $G(g)=1/3$ and $G(r)=G(X^3)=1$.

Source: posed as an exercise in K. Buzzard, [*L-functions*, Sheet 2](https://www.ma.imperial.ac.uk/~buzzard/maths/teaching/08Aut/Tate/exsht2.pdf),
problem 3, p. 1; the sharpness example is derived here. -/
public theorem three_adic_gauss_division_sharp :
    let g : ℚ_[3][X] := 3*X^2+3
    let q : ℚ_[3][X] := C (3:ℚ_[3])⁻¹*X
    let G := gaussNorm (NormedField.toAbsoluteValue ℚ_[3]) 1
    (X:ℚ_[3][X])^3=q*g+(-X) ∧ (-X:ℚ_[3][X]).degree<g.degree ∧
      G q=3 ∧ G g=1/3 ∧ G (-X)=1 ∧ G (X^3)=1 := by
  let v := NormedField.toAbsoluteValue ℚ_[3]; let G := gaussNorm v 1
  have hv : IsNonarchimedean v := Padic.nonarchimedean
  have hX (i : ℕ) : G (X^i)=1 := by
    change gaussNorm v 1 (X^i)=1
    rw [show (X:ℚ_[3][X])^i=monomial i 1 by rw [← C_mul_X_pow_eq_monomial]; simp]
    simp
  have h1 : G X=1 := by simpa using hX 1
  have h3 : v 3=1/3 := by
    change ‖(3:ℚ_[3])‖=1/3; simpa [one_div] using Padic.norm_p (p := 3)
  have hp : G 3=1/3 := by change gaussNorm v 1 (C 3)=_; rw [gaussNorm_C,h3]
  have hg : G (3*X^2+3)=1/3 := by
    apply le_antisymm
    · apply (isNonarchimedean_gaussNorm v hv (zero_le_one' ℝ) _ _).trans
      change max (gaussNorm v 1 (3*X^2)) (G 3) ≤ _
      rw [gaussNorm_mul hv zero_lt_one]; change max (G 3*G (X^2)) (G 3) ≤ _
      rw [hp,hX]; norm_num
    · have h := (3*X^2+3 : ℚ_[3][X]).le_gaussNorm v (zero_le_one' ℝ) 0
      simpa [G,coeff_add,coeff_ofNat_mul,coeff_X_pow,h3] using h
  let : IsAbsoluteValue G := gaussNorm_isAbsoluteValue hv zero_lt_one
  refine ⟨?_,?_,?_,hg,(IsAbsoluteValue.abv_neg G X).trans h1,hX 3⟩
  · have he : C (3:ℚ_[3])⁻¹ * (3 : ℚ_[3][X])=1 := by
      rw [← map_ofNat C 3,← C_mul,inv_mul_cancel₀ (by norm_num),C_1]
    linear_combination -(X^3+X)*he
  · rw [degree_neg,degree_X]
    have he : (3*X^2+3 : ℚ_[3][X]).degree=2 := by compute_degree!
    rw [he]; decide
  · change gaussNorm v 1 (C (3:ℚ_[3])⁻¹*X)=3
    rw [gaussNorm_mul hv zero_lt_one,gaussNorm_C,map_inv₀,h3]
    change (1/3:ℝ)⁻¹*G X=3; rw [h1]; norm_num

end MetaMathlibExt
