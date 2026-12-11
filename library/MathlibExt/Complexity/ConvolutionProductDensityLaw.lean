/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeConvolution
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Independent cube inputs multiply to the convolution density.**
For nonnegative mean-one densities $f,g$, the product of independent draws has density
$h=f*g$. Its expectation on every test is the independent input expectation at the product.
Convolution evaluates translated tests under $f$, and at the identity gives the unshifted
expectation. Conditional on any output $z$ with $h(z)>0$, the first factor has normalized
density $f(x)g(zx)/h(z)$, with the second factor then fixed by $x$ and $z$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Propositions 1.25 and 1.26, p. 30, give the translation-expectation
interpretation of cube convolution and the density of the sum of independent cube inputs.
Exercise 1.22, p. 37, asks to verify both. The test-function pushforward and explicit
conditional law on each positive-mass product fiber are proved here in multiplicative sign
notation. -/
theorem convolution_product_density_law {n : ℕ} (f g : BoolCube n → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (mf : (𝔼 x, f x) = 1) (mg : (𝔼 x, g x) = 1) :
    let h := boolConv f g
    (∀ u z, boolConv f u z=(𝔼 x,f x*u (cubeMul z x))) ∧
      (∀ u, boolConv f u (fun _ => true)=(𝔼 x,f x*u x)) ∧
      (∀ z, 0 ≤ h z) ∧ (𝔼 z,h z)=1 ∧
      (∀ u : BoolCube n → ℝ, (𝔼 z,h z*u z)=(𝔼 x,𝔼 y,f x*g y*u (cubeMul x y))) ∧
      ∀ z,0 < h z →
        let q := fun x => f x*g (cubeMul z x)/h z
        (∀ x,0 ≤ q x) ∧ (𝔼 x,q x)=1 ∧ ∀ t : BoolCube n → BoolCube n → ℝ,
                       h z*(𝔼 x,q x*t x (cubeMul z x))=
                         𝔼 x,f x*g (cubeMul z x)*t x (cubeMul z x) := by
  intro h
  have unit (x : BoolCube n) : cubeMul (fun _ => true) x=x := by
    funext i; dsimp only [cubeMul]; cases x i <;> rfl
  have law (u : BoolCube n → ℝ) : (𝔼 z,h z*u z)=𝔼 x,𝔼 y,f x*g y*u (cubeMul x y) := by
    dsimp only [h,boolConv]; simp_rw [expect_mul]; rw [expect_comm]; apply expect_congr rfl
    intro x _; rw [←expect_comp_cubeMul (fun y => f x*g y*u (cubeMul x y)) x]
    simp_rw [cubeMul_comm x (cubeMul _ x),cubeMul_cubeMul_self]
  refine ⟨fun _ _ => rfl,fun u => by dsimp only [boolConv]; simp_rw [unit],
    fun z => expect_nonneg (fun x _ => mul_nonneg (hf x) (hg _)),?_,law,?_⟩
  · have e := law (fun _ => 1); simpa only [mul_one,←mul_expect,mg,mf] using e
  · intro z pos q; refine ⟨fun x => div_nonneg (mul_nonneg (hf x) (hg _)) pos.le,?_,?_⟩
    · dsimp only [q]; rw [←expect_div]; exact div_self pos.ne'
    · intro t; dsimp only [q]; simp_rw [div_mul_eq_mul_div,←expect_div]; field_simp

end BooleanCube
