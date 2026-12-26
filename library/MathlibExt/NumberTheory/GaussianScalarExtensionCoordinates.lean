/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.BaseChange
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Explicit scalar extensions of the Gaussian rational algebra

## References

* A. Sutherland, *18.785 Number Theory I*, Fall 2025, Lecture 4, Example 4.44.
-/

namespace QuadraticAlgebra
open scoped TensorProduct
private abbrev QI := QuadraticAlgebra ℚ (-1) 0
private abbrev Ext (S : Type*) [CommRing S] [Algebra ℚ S] :=
  QuadraticAlgebra S (algebraMap ℚ S (-1)) (algebraMap ℚ S 0)

private noncomputable def realGaussian : Ext ℝ ≃ₐ[ℝ] ℂ :=
  AlgEquiv.ofCommutes
    { toFun x := ⟨x.re,x.im⟩
      invFun z := ⟨z.re,z.im⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' x y := rfl
      map_mul' x y := by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]; ring }
    (fun _ ↦ rfl)

private noncomputable def splitGaussian : Ext ℂ ≃ₐ[ℂ] ℂ × ℂ :=
  AlgEquiv.ofCommutes
    { toFun x := (x.re+Complex.I*x.im,x.re-Complex.I*x.im)
      invFun z := ⟨(z.1+z.2)/2,(z.1-z.2)/(2*Complex.I)⟩
      left_inv x := by ext <;> dsimp <;> field_simp <;> ring
      right_inv z := by apply Prod.ext <;> dsimp <;> field_simp <;> ring
      map_add' x y := by apply Prod.ext <;> dsimp <;> ring
      map_mul' x y := by
        apply Prod.ext <;> simp only [re_mul,im_mul,Prod.fst_mul,Prod.snd_mul,map_neg,map_one,map_zero]
        all_goals linear_combination (norm := ring1) -x.im*y.im*Complex.I_sq }
    (fun r ↦ by
      change (r + Complex.I * 0, r - Complex.I * 0) = (r, r)
      simp)

/-- **Real scalar extension of the Gaussian rational algebra.**
Let $A=\mathbb Q[j]/(j^2+1)$, with coordinates $s+tj$ for $s,t\in\mathbb Q$. The real algebra
$\mathbb R\otimes_{\mathbb Q}A$ is isomorphic to $\mathbb C$; a simple tensor
$r\otimes(s+tj)$ maps to the complex number with real part $rs$ and imaginary part $rt$.

Source: A. Sutherland, [*18.785 Number Theory I*, Lecture 4](https://math.mit.edu/classes/18.785/2025/LectureNotes4.pdf), Fall 2025, Example 4.44, pp. 10–11, for the isomorphism with $\mathbb C$; the formula on simple tensors is derived here. -/
public theorem gaussian_real_base_change :
    ∃ e : ℝ ⊗[ℚ] QuadraticAlgebra ℚ (-1) 0 ≃ₐ[ℝ] ℂ, ∀ r a b,
      e (r ⊗ₜ[ℚ] (⟨a,b⟩ : QuadraticAlgebra ℚ (-1) 0)) = ⟨r * (a : ℝ), r * (b : ℝ)⟩ := by
  refine ⟨(baseChangeEquiv ℝ (-1 : ℚ) 0).trans realGaussian,?_⟩
  intro r a b; rw [AlgEquiv.trans_apply,baseChangeEquiv_tmul]; rfl

/-- **Two complex evaluations and orthogonal idempotents of the Gaussian algebra.**
Let $A=\mathbb Q[j]/(j^2+1)$, let $i\in\mathbb C$ be the imaginary unit, and write
$J=1\otimes j$ in $B=\mathbb C\otimes_{\mathbb Q} A$. The two evaluations $J\mapsto i,-i$
give a complex algebra isomorphism $e:B\to\mathbb C\times\mathbb C$. Its inverse sends
$(u,v)$ to $((u+v)/2)1+((u-v)/(2i))J$. The inverse images of $(1,0)$ and $(0,1)$ are
idempotents with product zero and sum one.

Source: A. Sutherland, [*18.785 Number Theory I*, Lecture 4](https://math.mit.edu/classes/18.785/2025/LectureNotes4.pdf), Fall 2025, Example 4.44, pp. 10–11, for the two evaluations and their inverse; the idempotents follow here. -/
public theorem gaussian_quadratic_scalar_extension_coordinates :
    let A := QuadraticAlgebra ℚ (-1) 0
    let J := (1 : ℂ) ⊗ₜ[ℚ] (⟨0,1⟩ : A)
    ∃ e : ℂ ⊗[ℚ] A ≃ₐ[ℂ] ℂ × ℂ, e J = (Complex.I, -Complex.I) ∧
      (∀ u v : ℂ, e.symm (u,v) = ((u+v)/2) • 1 + ((u-v)/(2*Complex.I)) • J) ∧
      let p := e.symm (1,0)
      let q := e.symm (0,1)
      p*p=p ∧ q*q=q ∧ p*q=0 ∧ p+q=1 := by
  intro A J
  let e := (baseChangeEquiv ℂ (-1 : ℚ) 0).trans splitGaussian
  have eJ : e J = (Complex.I,-Complex.I) := by
    dsimp only [e,J,AlgEquiv.trans_apply]; rw [baseChangeEquiv_tmul]
    simp only [one_smul]; change (_,_) = _
    simp [mapRingHom]
  refine ⟨e,eJ,?_,?_,?_,?_,?_⟩
  · intro u v; apply e.injective
    rw [AlgEquiv.apply_symm_apply,map_add,map_smul,map_smul,map_one,eJ]
    apply Prod.ext <;> dsimp <;> field_simp <;> ring
  all_goals apply e.injective; simp [Prod.ext_iff]

end QuadraticAlgebra
