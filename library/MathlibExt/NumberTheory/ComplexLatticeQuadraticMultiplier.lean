/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Elliptic.ComplexMultiplication
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic

/-!
# Noninteger multipliers of a period lattice

## References

* J. S. Milne, *Elliptic Curves*, second edition, III Proposition 3.17.
-/

namespace PeriodPair
open Polynomial IntermediateField
open scoped IntermediateField

/-- **A period lattice has a noninteger multiplier exactly when its period ratio is quadratic.**
For $\Lambda=\mathbb Z\omega_1+\mathbb Z\omega_2$ with $\tau=\omega_1/\omega_2$ in the
upper half-plane, a complex number outside $\mathbb Z$ preserves $\Lambda$ under
multiplication if and only if $[\mathbb Q(\tau):\mathbb Q]=2$.

Source: J. S. Milne, [*Elliptic Curves*, second edition](https://www.jmilne.org/math/Books/EC2.pdf), 2021, Chapter III, Proposition 3.17, pp. 99–100, applied to the lattice multiplier ring. -/
public theorem complex_lattice_multiplier_iff_quadratic_period (L : PeriodPair)
    (hτ : 0 < (L.ω₁ / L.ω₂).im) :
    (∃ α ∈ L.endomorphismRing, ∀ n : ℤ, α ≠ n) ↔ Module.finrank ℚ ℚ⟮L.ω₁ / L.ω₂⟯ = 2 := by
  let τ := L.ω₁/L.ω₂
  have w : L.ω₂ ≠ 0 := by intro e; rw [e,div_zero] at hτ; exact lt_irrefl _ hτ
  have ratio : τ*L.ω₂=L.ω₁ := div_mul_cancel₀ _ w
  have nrat : τ ∉ (⊥ : IntermediateField ℚ ℂ) := by
    rintro ⟨a,ha⟩; have e := congrArg Complex.im ha
    change (a:ℂ).im = τ.im at e; simp only [Complex.ratCast_im] at e; exact hτ.ne e
  constructor
  · rintro ⟨α,h,hn⟩
    obtain ⟨a,b,hab⟩ := mem_lattice.mp (h _ L.ω₁_mem_lattice)
    obtain ⟨c,d,hcd⟩ := mem_lattice.mp (h _ L.ω₂_mem_lattice)
    have αeq : α=c*τ+d := by apply mul_right_cancel₀ w; linear_combination -hcd - c*ratio
    have cn : c≠0 := by intro e; rw [e,Int.cast_zero,zero_mul,zero_add] at αeq; exact hn d αeq
    have root : (c:ℂ)*τ^2+(d-a)*τ-b=0 := by
      apply mul_right_cancel₀ w; rw [αeq] at hab; linear_combination -hab + (c*τ+d-a)*ratio
    let q : ℚ[X] := C (c:ℚ)*X^2+C ((d-a:ℤ):ℚ)*X-C (b:ℚ)
    have deg : q.natDegree=2 := by dsimp [q]; compute_degree!
    have q0 : q≠0 := by intro e; simp [e] at deg
    have eval : aeval τ q=0 := by simpa [q] using root
    have intg : IsIntegral ℚ τ := (show IsAlgebraic ℚ τ from ⟨q,q0,eval⟩).isIntegral
    have le := natDegree_le_of_dvd (minpoly.dvd ℚ τ eval) q0
    have pos := minpoly.natDegree_pos intg
    have ne : Module.finrank ℚ ℚ⟮τ⟯ ≠ 1 := fun e => nrat (finrank_adjoin_simple_eq_one_iff.mp e)
    change Module.finrank ℚ ℚ⟮τ⟯=2; rw [adjoin.finrank intg] at ne ⊢; omega
  · intro h; change Module.finrank ℚ ℚ⟮τ⟯=2 at h
    let : FiniteDimensional ℚ ℚ⟮τ⟯ := FiniteDimensional.of_finrank_pos (by omega)
    have intg : IsIntegral ℚ τ := by
      exact (isIntegral_algHom_iff ℚ⟮τ⟯.val ℚ⟮τ⟯.val.injective).mpr
        (IsIntegral.of_finite ℚ (AdjoinSimple.gen ℚ τ))
    let f := minpoly ℚ τ
    have deg : f.natDegree=2 := by rwa [adjoin.finrank intg] at h
    let a := f.coeff 1; let b := f.coeff 0
    have r : τ^2+(a:ℂ)*τ+b=0 := by
      have E := minpoly.aeval ℚ τ
      change aeval τ f=0 at E; rw [aeval_eq_sum_range' (n := 3) (by omega)] at E
      have m : f.coeff 2=1 := by rw [←deg,coeff_natDegree]; exact (minpoly.monic intg).leadingCoeff
      simpa [Finset.sum_range_succ,m,a,b,Algebra.smul_def,add_comm,add_left_comm] using E
    let C' : ℤ := (a.den:ℤ)*b.den
    let A' : ℤ := a.num*b.den; let B' : ℤ := b.num*a.den
    have scaleA : (C':ℂ)*a=A' := by
      dsimp [C',A']; push_cast; have H := congrArg (fun x:ℚ => (x:ℂ)) a.mul_den_eq_num
      push_cast at H; linear_combination (b.den:ℂ)*H
    have scaleB : (C':ℂ)*b=B' := by
      dsimp [C',B']; push_cast; have H := congrArg (fun x:ℚ => (x:ℂ)) b.mul_den_eq_num
      push_cast at H; linear_combination (a.den:ℂ)*H
    have root : (C':ℂ)*τ^2= -A'*τ-B' := by linear_combination (C':ℂ)*r - τ*scaleA-scaleB
    refine ⟨C'*τ,?_,?_⟩
    · intro z hz; obtain ⟨i,j,rfl⟩ := mem_lattice.mp hz
      apply mem_lattice.mpr; refine ⟨-i*A'+j*C',-i*B',?_⟩; push_cast
      linear_combination -i*L.ω₂*root - (-i*A'+j*C'-C'*τ*i)*ratio
    · intro n e
      have H := congrArg Complex.im e
      have hp : 0 < (C':ℝ) := by dsimp [C']; norm_cast; exact mul_pos a.den_pos b.den_pos
      simp only [Complex.mul_im,Complex.intCast_re,Complex.intCast_im,zero_mul,add_zero] at H
      exact (mul_pos hp hτ).ne' H

end PeriodPair
