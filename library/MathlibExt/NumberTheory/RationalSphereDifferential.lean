/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Meromorphic.RiemannSphere
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Orders of a rational differential on the Riemann sphere

## References

* J. S. Milne, *Modular Functions and Modular Forms*, v1.31, Example 1.11, p. 18; p. 21 and
  Corollary 1.21, p. 21; Example 1.23, p. 22.
-/

open Filter
open scoped Topology
namespace Polynomial

open Classical in
/-- **Orders of a nonzero rational differential on the Riemann sphere.**
Let $P$ and $Q$ be nonzero complex polynomials, $f(z)=P(z)/Q(z)$ the coefficient of
$\omega=f\,dz$ in the finite chart, and $g(w)=-f(1/w)/w^2$ its coefficient in the chart
$w=1/z$ at infinity. Then the meromorphic order of $f$ at every $z\in\mathbb C$ is the root
multiplicity of $P$ at $z$ minus that of $Q$; the order of $g$ at $0$ is
$\deg Q-\deg P-2$; and the sum of the orders of $f$ over the roots of $P$ and of $Q$, plus the
order of $g$ at $0$, is $-2$.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf),
v1.31: Example 1.11, p. 18, for the change of the coefficient of a differential between the
charts $z$ and $1/z$; p. 21, for the definition of $\mathrm{ord}_P(\omega)$ and
$\mathrm{div}(\omega)$, and Corollary 1.21, p. 21, with Example 1.23, p. 22, for
$\deg\mathrm{div}(\omega)=2g-2=-2$ for every nonzero differential on the sphere
(not read; unverified). The pointwise orders come from
`Polynomial.meromorphicOrderAt_eval_div` and `Polynomial.meromorphicOrderAt_eval_div_comp_inv`
(module `MathlibExt.Analysis.Meromorphic.RiemannSphere`). -/
public theorem rational_differential_orders_on_riemann_sphere {P Q : ℂ[X]}
    (hP : P ≠ 0) (hQ : Q ≠ 0) :
    let f := fun z : ℂ => P.eval z/Q.eval z
    let inf := fun w : ℂ => -(f w⁻¹)/w^2
    let S := P.roots.toFinset ∪ Q.roots.toFinset
    (∀ z : ℂ, meromorphicOrderAt f z=((P.rootMultiplicity z:ℤ)-Q.rootMultiplicity z : ℤ)) ∧
      meromorphicOrderAt inf 0=((Q.natDegree:ℤ)-P.natDegree-2 : ℤ) ∧
        (∑ z ∈ S, (meromorphicOrderAt f z).untop₀)+(meromorphicOrderAt inf 0).untop₀= -2 := by
  classical
  intro f inf S
  have fin := fun z => meromorphicOrderAt_eval_div hP hQ z
  have I : meromorphicOrderAt inf 0=((Q.natDegree:ℤ)-P.natDegree-2 : ℤ) := by
    change meromorphicOrderAt (-(fun w : ℂ => P.eval w⁻¹/Q.eval w⁻¹) / (id:ℂ → ℂ)^2) 0=_
    rw [meromorphicOrderAt_div ((meromorphicAt_eval_div_comp_inv P Q).neg)
      (MeromorphicAt.id 0 |>.pow 2),
      ←meromorphicOrderAt_neg,meromorphicOrderAt_eval_div_comp_inv hP hQ,
      meromorphicOrderAt_pow (MeromorphicAt.id 0),meromorphicOrderAt_id]
    rfl
  refine ⟨fin,I,?_⟩
  have a := sum_rootMultiplicity_eq_natDegree (IsAlgClosed.splits P) (S := S)
    Finset.subset_union_left
  have b := sum_rootMultiplicity_eq_natDegree (IsAlgClosed.splits Q) (S := S)
    Finset.subset_union_right
  simp only [f,fin,I,WithTop.untop₀_coe,Finset.sum_sub_distrib]; omega

end Polynomial
