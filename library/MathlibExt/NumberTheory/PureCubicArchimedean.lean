/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

/-!
# The pure cubic field at infinity

Over the complex numbers the generator can go to any of three explicit values. After
extending scalars to the reals, evaluation at the real root and at one nonreal root gives
a real algebra isomorphism with a product. A real quadratic interpolation constructs its inverse.

## References

* A. Sutherland, MIT 18.785, Fall 2021, Lecture 13, Corollary 13.9 and Example 13.10, pp. 3–4,
  <https://ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/mit18_785f21_lec13.pdf>.
-/

namespace MathlibExt.NumberTheory

open Polynomial AdjoinRoot ComplexConjugate

private noncomputable abbrev f (R : Type*) [CommRing R] : R[X] := X^3-2

private lemma real_iso {c : ℝ} {b : ℂ} (hc : c ^ 3 = 2) (hp : 0 < c)
    (hb : b ^ 2 + (c : ℂ) * b + (c : ℂ) ^ 2 = 0) (hi : b.im ≠ 0) :
    ∃ e : AdjoinRoot (f ℝ) ≃ₐ[ℝ] ℝ × ℂ, e (root (f ℝ)) = (c,b) := by
  have hr : b^3 = 2 := by
    have hc' : (c:ℂ)^3 = 2 := by exact_mod_cast hc
    linear_combination (b-c)*hb + hc'
  let A := AdjoinRoot (f ℝ)
  let φ : A →ₐ[ℝ] ℝ × ℂ := liftAlgHom _ (Algebra.ofId ..) (c,b) (by
    simp only [Algebra.toRingHom_ofId,eval₂_sub,eval₂_X_pow,Prod.pow_mk,eval₂_ofNat]
    apply Prod.ext <;> simp [hc,hr])
  have gen : φ (root (f ℝ)) = (c,b) := liftAlgHom_root ..
  let α := root (f ℝ); let C' := algebraMap ℝ A
  have sur : Function.Surjective φ := by
    rintro ⟨x,z⟩
    let u := z.im/b.im; let v := z.re-u*b.re; let t := (x-v-u*c)/(3*c^2)
    refine ⟨C' v+C' u*α+C' t*(α^2+C' c*α+C' (c^2)),?_⟩
    simp only [C',α,map_add,map_mul,map_pow,AlgHom.commutes,gen]
    apply Prod.ext
    · change v+u*c+t*(c^2+c*c+c^2)=x
      dsimp [t]; field_simp [hp.ne']; ring
    · change (v:ℂ)+u*b+t*(b^2+c*b+(c:ℂ)^2)=z
      rw [hb,mul_zero,add_zero]; apply Complex.ext
      · simp [v]
      · simp [u,hi]
  have hm : (f ℝ).Monic := by dsimp [f]; monicity!
  have := hm.finite_adjoinRoot
  have d : Module.finrank ℝ A = Module.finrank ℝ (ℝ × ℂ) := by
    rw [Module.finrank_prod,Module.finrank_self,Complex.finrank_real_complex]
    calc Module.finrank ℝ A = (powerBasis hm.ne_zero).dim := (powerBasis hm.ne_zero).finrank
         _ = 3 := by change (f ℝ).natDegree = 3; dsimp [f]; compute_degree!
  exact ⟨AlgEquiv.ofBijective φ ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank d
    (f := φ.toLinearMap)).mpr sur,sur⟩,gen⟩

/-- **Archimedean embeddings and real factors of the cube-root-of-two field.**
Write $c$ for the positive real cube root of two and $b=c(-1+i\sqrt3)/2$. The possible
images of the generator under rational embeddings into the complex numbers are exactly
$c,b,\bar b$. They are distinct, and only $c$ is real. Over the reals evaluation at $c$
and $b$ identifies the cubic quotient algebra with $\mathbb R\times\mathbb C$.

Source: A. Sutherland, MIT 18.785, Fall 2021, Lecture 13, Corollary 13.9 and Example 13.10,
pp. 3–4, <https://ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/mit18_785f21_lec13.pdf>.
The explicit real algebra isomorphism is derived here. -/
public theorem pure_cubic_two_archimedean :
    ∃ c : ℝ, 0 < c ∧ c^3=2 ∧
      let b : ℂ := ⟨-c/2,c*Real.sqrt 3/2⟩
      0 < b.im ∧ (conj b).im < 0 ∧
      Set.range (fun σ : AdjoinRoot (X^3-2 : ℚ[X]) →ₐ[ℚ] ℂ ↦ σ (root _)) = {(c:ℂ),b,conj b} ∧
      Function.Injective (fun σ : AdjoinRoot (X^3-2 : ℚ[X]) →ₐ[ℚ] ℂ ↦ σ (root _)) ∧
      ∃ e : AdjoinRoot (X^3-2 : ℝ[X]) ≃ₐ[ℝ] ℝ × ℂ, e (root _) = (c,b) := by
  let c := (2:ℝ)^(1/3:ℝ)
  have hc : c^3 = 2 := by dsimp [c]; rw [← Real.rpow_mul_natCast (by norm_num)]; norm_num
  have hp : 0 < c := by dsimp [c]; positivity
  refine ⟨c,hp,hc,?_⟩; intro b
  have hi : 0 < b.im := by dsimp [b]; positivity
  have hs := Real.sq_sqrt (show 0 ≤ (3:ℝ) by norm_num)
  have hb : b^2+(c:ℂ)*b+(c:ℂ)^2=0 := by
    apply Complex.ext <;> simp [b,sq,Complex.mul_re,Complex.mul_im] <;>
      nlinarith [congrArg (fun t : ℝ ↦ c^2*t) hs]
  have hadd : b+conj b = -(c:ℂ) := by apply Complex.ext <;> simp [b]
  have hmul : b*conj b = (c:ℂ)^2 := by linear_combination b*hadd - hb
  have hc' : (c:ℂ)^3 = 2 := by exact_mod_cast hc
  refine ⟨hi,by simpa using hi,?_,fun _ _ H ↦ AdjoinRoot.algHom_ext H,real_iso hc hp hb hi.ne'⟩
  ext x
  have eq : (x-c)*(x-b)*(x-conj b) = x^3-2 := by
    linear_combination -(x-c)*x*hadd + (x-c)*hmul - hc'
  constructor
  · rintro ⟨σ,rfl⟩
    have he := aeval_algHom_eq_zero (f ℚ) σ
    simp only [f,map_sub,map_pow,aeval_X,map_ofNat] at he
    rw [he] at eq; simpa [mul_eq_zero,sub_eq_zero,or_assoc] using eq
  · intro h; have he : x^3 = 2 := by
      have hh : (x-c)*(x-b)*(x-conj b)=0 := by simpa [mul_eq_zero,sub_eq_zero,or_assoc] using h
      rw [eq] at hh; exact sub_eq_zero.mp hh
    exact ⟨liftAlgHom _ (Algebra.ofId ..) x (by simpa [f] using sub_eq_zero.mpr he),
      liftAlgHom_root ..⟩

end MathlibExt.NumberTheory
