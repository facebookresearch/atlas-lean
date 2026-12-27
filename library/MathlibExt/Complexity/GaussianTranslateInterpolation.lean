/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import MathlibExt.Analysis.SpecialFunctions.ExpSumZeros
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Finset
open scoped BigOperators

/-- **Fixed-width Gaussian translates interpolate arbitrary samples at any distinct sites.**
Take $n$ distinct real centers and one positive variance. At any $n$ strictly increasing
real sampling locations the values of a linear combination of their Gaussian kernels can
be prescribed arbitrarily: exactly one set of real weights realizes them. Thus a nonzero
combination cannot vanish at $n$ distinct locations. Both positive and negative weights
are allowed, and no uniform spacing condition is imposed on either list.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, specifies the standard Gaussian density. The
zero-count and interpolation properties for a finite family of equal-variance Gaussian
translates at arbitrary ordered sites are proved here. -/
theorem gaussian_translate_interpolation (n : ℕ) (u x : Fin n → ℝ) (v : ℝ) (hv : 0 < v)
    (centers : Function.Injective u) (sites : StrictMono x) :
    let K := fun j t => exp (-((t-u j)^2)/(2*v))
    let sample := fun (c : Fin n → ℝ) (i : Fin n) => ∑ j,c j*K j (x i)
    (∀ c, (∀ i,sample c i=0) → ∀ j,c j=0) ∧
      ∀ y : Fin n → ℝ,∃! c,sample c=y := by
  classical
  intro K sample
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := {
    toFun := sample
    map_add' := fun a b => by funext i; simp [sample,add_mul,sum_add_distrib]
    map_smul' := fun r a => by funext i; simp [sample,mul_assoc,←mul_sum] }
  have zero c (z : ∀ i,sample c i=0) j : c j=0 := by
    let l := fun j => u j/v; let w := fun j => c j*exp (-(u j)^2/(2*v))
    have sep : Function.Injective l := fun i j e => centers ((div_left_inj₀ hv.ne').mp e)
    have kernel i k : K k (x i)=exp (-((x i)^2)/(2*v))*exp (-(u k)^2/(2*v))*exp (l k*x i) := by
      dsimp only [K,l]; rw [←exp_add,←exp_add]; congr 1; ring
    have h i : (∑ k,w k*exp (l k*x i))=0 := by
      apply mul_left_cancel₀ (exp_pos (-((x i)^2)/(2*v))).ne'; rw [mul_zero,mul_sum,←z i]
      apply sum_congr rfl; intro k _; rw [kernel]; dsimp only [w]; ring
    have negInj : Function.Injective (fun k => -l k) := fun i j e => sep (neg_inj.mp e)
    let cf : ℝ → ℝ := fun r => ∑ k, if -l k = r then w k else 0
    have cfl k : cf (-l k) = w k := by
      dsimp only [cf]
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb; simp only [ite_eq_right_iff]; intro e; exact absurd (negInj e) hb
      · simp
    have all := Real.eq_zero_of_sum_mul_exp_eq_zero (S := univ.image (fun k => -l k))
      (P := univ.image x)
      (by rw [card_image_of_injective _ negInj, card_image_of_injective _ sites.injective]) cf
      (by
        intro a ha
        obtain ⟨i, -, rfl⟩ := mem_image.mp ha
        rw [sum_image negInj.injOn]
        simp only [cfl]
        rw [← h i]
        apply sum_congr rfl; intro k _; congr 2; ring)
    have wj : w j = 0 := by rw [← cfl j]; exact all _ (mem_image_of_mem _ (mem_univ j))
    exact (mul_eq_zero.mp wj).resolve_right (exp_ne_zero _)
  have inj : Function.Injective L := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
    intro c z; funext j; exact zero c (fun i => congrFun z i) j))
  have sur := (LinearMap.injective_iff_surjective (f := L)).mp inj
  refine ⟨zero,fun y => ?_⟩; obtain ⟨c,e⟩ := sur y; exact ⟨c,e,fun d h => inj (h.trans e.symm)⟩

end MathlibExt.Probability
