/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GaussianProcessRegression
public import Cslib.Algorithms.Lean.TimeM
public import MathlibExt.Analysis.InnerProductSpace.PositiveDefiniteKernel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Positive semi-definiteness of the generic string kernel

Giguère, Marchand, Laviolette, Drouin and Corbeil (2013) compare short amino-acid sequences with
the *generic string (GS) kernel*: it sums, over all pairs of substrings of equal length `l ≤ L` of
two strings `x, x'`, a Gaussian penalty on the shift `i - j` of their starting positions times a
Gaussian RBF kernel of the physico-chemical encodings `ψ_l` of the two substrings. Their
Theorem 1 replaces the two Gaussian factors by a self-convolution `A` and positive semi-definite
kernels `K_l`, and shows that the resulting kernel is positive semi-definite, so the GS kernel is
too, and kernel ridge regression with it has a unique solution. Grouping the terms by starting
positions gives a dynamic program in which the inner sums share prefixes.

## Main definitions

* `genericStringKernel ψ L σp σc`: the GS kernel.
* `substringPairKernel L A K`: the kernel of the source's Theorem 1.

## Main results

* `isPosDefKernel_genericStringKernel`: the source's Theorem 1; the positive semi-definiteness of
  the GS kernel; its feature map; the existence and uniqueness of the kernel ridge regression
  solution; the norm identity `‖ψ_l(y) - ψ_l(y')‖² = ∑ₖ E(y_k, y'_k)`; the regrouped formula
  `GS = ∑ᵢ ∑ⱼ e^{-(i-j)²/(2σp²)} B_{i,j}`; and the cost of computing it with the incremental
  inner sums, in Cslib's cost monad `TimeM`.

## Conventions

Strings are lists over an alphabet `α` (any type), with positions counted from `0`: for
`i + l ≤ |x|`, the window `x_{i+1..i+l}` of the source is `substringWindow x l i`, the word of the
`l` letters of `x` at positions `i, …, i + l - 1`, and there are `|x| + 1 - l` windows of length
`l` (none when `|x| < l`). Words of length `l` are maps `Fin l → α`. The concatenation `ψ_l(y)` of
`ψ(y_1), …, ψ(y_l) ∈ ℝ^d` is `concatEncoding ψ l y ∈ ℝ^{ld}`, whose coordinate `d k + p` is
coordinate `p` of `ψ(y_{k+1})`. A symmetric positive semi-definite kernel is an
`IsPosDefKernel`: all its kernel matrices are symmetric positive semidefinite.

## Cost model

The computation of `isPosDefKernel_genericStringKernel`, item 7, charges one operation for each
step of the inner sums: reading `E` at one pair of letters, one exponential, one product and one
addition. Reading the strings, the positional weights `e^{-(i-j)²/(2σp²)}` and the outer
additions are free, and so is the precomputation of `E`, which the source leaves out of its count
as well. So the count is that of the inner sums only, the part of the source's
`O(|x| |x'| L)` time that their incremental accumulation concerns; it is `0` for `L = 0`,
although the computation visits `(|x| + 1)(|x'| + 1)` cells.

## References

* S. Giguère, M. Marchand, F. Laviolette, A. Drouin and J. Corbeil, *Learning a peptide-protein
  binding affinity predictor with kernel ridge regression*, BMC Bioinformatics 14 (2013), 82,
  Eqs. (1)–(11), Theorem 1 and its proof in Additional file 1.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.Bioinformatics.StringKernels

open MeasureTheory Real Matrix Cslib.Algorithms.Lean
open MathlibExt.Analysis.InnerProductSpace.PositiveDefiniteKernel
open Cslib.MachineLearning.GaussianProcessRegression (kernelMatrix isUnit_det_kernelMatrix_add)
open scoped RealInnerProductSpace

variable {α : Type u}

/-! ### Definitions -/

-- The window `x_{i+1..i+l}`: the word of the `l` letters of `x` at positions `i, …, i + l - 1`
-- (counted from `0`), for each of the `|x| + 1 - l` starting positions `i`.
def substringWindow (x : List α) (l : ℕ) (i : Fin (x.length + 1 - l)) : Fin l → α :=
  fun k => x[(i : ℕ) + k]'(by have := i.2; have := k.2; omega)

/-- **Concatenated encoding of a word.** For an encoding $\psi : \alpha \to \mathbb{R}^d$ of the
letters of an alphabet $\alpha$ and a word $y = y_1 \cdots y_l$ of length $l$ over $\alpha$, the
encoding $\psi_l(y) \in \mathbb{R}^{ld}$ is the concatenation of $\psi(y_1), \dots, \psi(y_l)$,
whose coordinate $dk + p$ is coordinate $p$ of $\psi(y_{k+1})$.

Source: as defined on the repository page `generic-string-kernel.md` in the folder
`generic-string-kernel-for-peptides/` of
`graph/roadmap/Biology/bioinformatics/sequence-design-and-binding-prediction/`, which credits
S. Giguère, M. Marchand, F. Laviolette, A. Drouin and J. Corbeil, *Learning a peptide-protein
binding affinity predictor with kernel ridge regression*, BMC Bioinformatics 14 (2013), 82
(Eqs. (2)–(4)), and gives no full reference for it (not read; unverified). -/
def concatEncoding {d : ℕ} (ψ : α → EuclideanSpace ℝ (Fin d)) (l : ℕ) (y : Fin l → α) :
    EuclideanSpace ℝ (Fin (l * d)) :=
  WithLp.toLp 2 fun r => ψ (y (finProdFinEquiv.symm r).1) (finProdFinEquiv.symm r).2

/-- **Generic string kernel with general position and substring factors.** For a maximal
substring length `L`, a function `A : ℝ → ℝ` and, for each `l`, a function `K l` on pairs of words
of length `l` over the alphabet `α`, the kernel of two strings `x, x'` (lists over `α`) is
`K(x, x') = ∑_{l=1}^{L} ∑_{i=0}^{|x|-l} ∑_{j=0}^{|x'|-l} A(i - j) K_l(x_{i+1..i+l}, x'_{j+1..j+l})`.
Here `x_{i+1..i+l}` is the word of the `l` letters of `x` from position `i` on, positions being
counted from `0`; `i` runs over the `|x| + 1 - l` starting positions, none when `|x| < l`.
Source: S. Giguère, M. Marchand, F. Laviolette, A. Drouin and J. Corbeil, *Learning a
peptide-protein binding affinity predictor with kernel ridge regression*, BMC Bioinformatics 14
(2013), 82, Theorem 1. -/
def substringPairKernel (L : ℕ) (A : ℝ → ℝ) (K : (l : ℕ) → (Fin l → α) → (Fin l → α) → ℝ)
    (x x' : List α) : ℝ :=
  ∑ l ∈ Finset.Icc 1 L, ∑ i : Fin (x.length + 1 - l), ∑ j : Fin (x'.length + 1 - l),
    A (((i : ℕ) : ℝ) - (j : ℕ)) * K l (substringWindow x l i) (substringWindow x' l j)

/-- **Generic string kernel.** For an encoding `ψ : α → ℝ^d` of the letters of an alphabet `α`,
a maximal substring length `L` and real numbers `σp, σc`, the generic string (GS) kernel of two
strings `x, x'` (lists over `α`) is
`GS(x, x') = ∑_{l=1}^{L} ∑_{i=0}^{|x|-l} ∑_{j=0}^{|x'|-l} e^{-(i-j)²/(2σp²)} e^{-D/(2σc²)}`,
`D = ‖ψ_l(x_{i+1..i+l}) - ψ_l(x'_{j+1..j+l})‖²`. Here `x_{i+1..i+l}` is the word of the `l`
letters of `x` from position `i` on, positions being counted from `0` (`i` runs over the
`|x| + 1 - l` starting positions, none when `|x| < l`), and `ψ_l(y) ∈ ℝ^{ld}` is the concatenation
of `ψ(y_1), …, ψ(y_l)`, whose coordinate `d k + p` is coordinate `p` of `ψ(y_{k+1})`. The
definition accepts all real `σp, σc`, with the convention `x / 0 = 0`.
Source: S. Giguère, M. Marchand, F. Laviolette, A. Drouin and J. Corbeil, *Learning a
peptide-protein binding affinity predictor with kernel ridge regression*, BMC Bioinformatics 14
(2013), 82, Eqs. (2)–(4). -/
noncomputable def genericStringKernel {d : ℕ} (ψ : α → EuclideanSpace ℝ (Fin d)) (L : ℕ)
    (σp σc : ℝ) (x x' : List α) : ℝ :=
  ∑ l ∈ Finset.Icc 1 L, ∑ i : Fin (x.length + 1 - l), ∑ j : Fin (x'.length + 1 - l),
    exp (-(((i : ℕ) : ℝ) - (j : ℕ)) ^ 2 / (2 * σp ^ 2)) *
      exp (-‖concatEncoding ψ l (substringWindow x l i) -
        concatEncoding ψ l (substringWindow x' l j)‖ ^ 2 / (2 * σc ^ 2))

-- The incremental computation of the GS kernel, given the table `E` of `‖ψ(a) - ψ(a')‖²`: for
-- each cell `(i, j)`, `0 ≤ i ≤ |x|`, `0 ≤ j ≤ |x'|`, it runs over the first
-- `min(L, |x| - i, |x'| - j)` aligned letter pairs `(x_{i+k}, x'_{j+k})`, multiplies the running
-- product `t` (from `t = 1`) by `exp (-E(x_{i+k}, x'_{j+k}) / (2σc²))` and adds `t` to `B_{i,j}`,
-- one operation per pair; then it adds `e^{-(i-j)²/(2σp²)} B_{i,j}` to the total.
noncomputable def genericStringKernelTimed (E : α → α → ℝ) (L : ℕ) (σp σc : ℝ)
    (x x' : List α) : TimeM ℕ ℝ :=
  (List.range (x.length + 1)).foldlM (fun acc i =>
    (List.range (x'.length + 1)).foldlM (fun acc j => do
      let b ← ((List.zip (x.drop i) (x'.drop j)).take L).foldlM (fun (s : ℝ × ℝ) p => do
        TimeM.tick 1
        let t := s.1 * exp (-E p.1 p.2 / (2 * σc ^ 2))
        pure (t, s.2 + t)) (1, 0)
      pure (acc + exp (-((i : ℝ) - j) ^ 2 / (2 * σp ^ 2)) * b.2)) acc) 0

/-! ### Positive semi-definite kernels: closure properties used in the proofs -/

section Kernels

variable {X Y : Type*}

private theorem isPosDefKernel_comp {k : Y → Y → ℝ} (hk : IsPosDefKernel k) (f : X → Y) :
    IsPosDefKernel fun x x' => k (f x) (f x') :=
  fun n x => hk n (f ∘ x)

-- The Schur product theorem, for kernels.
private theorem isPosDefKernel_mul {k₁ k₂ : X → X → ℝ} (h₁ : IsPosDefKernel k₁)
    (h₂ : IsPosDefKernel k₂) : IsPosDefKernel fun x x' => k₁ x x' * k₂ x x' := by
  intro n x
  convert (h₁ n x).hadamard (h₂ n x) using 1
  ext i j
  simp [Matrix.hadamard]

private theorem isPosDefKernel_sum {ι : Type*} (s : Finset ι) {k : ι → X → X → ℝ}
    (h : ∀ i ∈ s, IsPosDefKernel (k i)) : IsPosDefKernel fun x x' => ∑ i ∈ s, k i x x' := by
  intro n x
  convert Matrix.posSemidef_sum s fun i hi => h i hi n x using 1
  ext a b
  simp [Matrix.sum_apply]

private theorem isPosDefKernel_one : IsPosDefKernel fun _ _ : X => (1 : ℝ) :=
  isPosDefKernel_of_eq_inner (fun _ => (1 : ℝ)) fun _ _ => by simp

private theorem isPosDefKernel_prod {ι : Type*} (s : Finset ι) {k : ι → X → X → ℝ}
    (h : ∀ i ∈ s, IsPosDefKernel (k i)) : IsPosDefKernel fun x x' => ∏ i ∈ s, k i x x' := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPosDefKernel_one
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact isPosDefKernel_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

-- A kernel summed over finitely many parts of each argument is positive semi-definite: its
-- features are the sums of the features of the parts.
private theorem isPosDefKernel_sum_sum {G : Y → Y → ℝ} (hG : IsPosDefKernel G) (n : X → ℕ)
    (p : (x : X) → Fin (n x) → Y) :
    IsPosDefKernel fun x x' => ∑ i, ∑ j, G (p x i) (p x' j) := by
  obtain ⟨H, _, _, _, φ, hφ⟩ := exists_featureMap_of_isPosDefKernel hG
  refine isPosDefKernel_of_eq_inner (fun x => ∑ i, φ (p x i)) fun x x' => ?_
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  exact Finset.sum_congr rfl fun j _ => hφ _ _

-- A self-convolution `A(z - z') = ∫ B(z - t) B(z' - t) dt` is a positive semi-definite kernel
-- on `ℝ`: its quadratic forms are integrals of squares.
private theorem isPosDefKernel_of_selfConv {A B : ℝ → ℝ}
    (hB : ∀ z z' : ℝ, Integrable fun t => B (z - t) * B (z' - t))
    (hA : ∀ z z' : ℝ, A (z - z') = ∫ t, B (z - t) * B (z' - t)) :
    IsPosDefKernel fun z z' : ℝ => A (z - z') := by
  intro n z
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    rw [hA, hA]
    congr 1
    ext t
    ring
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply]
    have h1 : ∀ i, v i * ∑ j, A (z i - z j) * v j =
        ∫ t, ∑ j, v i * v j * (B (z i - t) * B (z j - t)) := by
      intro i
      rw [integral_finsetSum _ fun j _ => (hB _ _).const_mul _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hA, integral_const_mul]
      ring
    simp_rw [h1]
    rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hB _ _).const_mul _]
    refine integral_nonneg fun t => ?_
    have h2 : ∑ i, ∑ j, v i * v j * (B (z i - t) * B (z j - t)) =
        (∑ i, v i * B (z i - t)) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h2]
    positivity

end Kernels

/-! ### The Gaussian factors -/

private theorem gaussian_mul_eq (σ z z' t : ℝ) (hσ : σ ≠ 0) :
    exp (-(z - t) ^ 2 / σ ^ 2) * exp (-(z' - t) ^ 2 / σ ^ 2) =
      exp (-(z - z') ^ 2 / (2 * σ ^ 2)) * exp (-(2 / σ ^ 2) * (t - (z + z') / 2) ^ 2) := by
  rw [← exp_add, ← exp_add]
  congr 1
  field_simp
  ring

-- The convolution of two Gaussians: the identity of the source's paragraph after Theorem 1,
-- `e^{-(z-z')²/(2σ²)} = (1/σ) √(2/π) ∫ e^{-(z-t)²/σ²} e^{-(z'-t)²/σ²} dt`.
private theorem integral_gaussian_mul_gaussian {σ : ℝ} (hσ : 0 < σ) (z z' : ℝ) :
    ∫ t, exp (-(z - t) ^ 2 / σ ^ 2) * exp (-(z' - t) ^ 2 / σ ^ 2) =
      σ * √(π / 2) * exp (-(z - z') ^ 2 / (2 * σ ^ 2)) := by
  simp_rw [gaussian_mul_eq σ z z' _ hσ.ne']
  rw [integral_const_mul, integral_sub_right_eq_self (μ := volume)
    (fun t => exp (-(2 / σ ^ 2) * t ^ 2)) ((z + z') / 2), integral_gaussian]
  have h : √(π / (2 / σ ^ 2)) = σ * √(π / 2) := by
    rw [show π / (2 / σ ^ 2) = σ ^ 2 * (π / 2) by field_simp, sqrt_mul (sq_nonneg _),
      sqrt_sq hσ.le]
  rw [h]
  ring

-- The Gaussian `e^{-z²/(2σ²)}` is a self-convolution, of `B(t) = c e^{-t²/σ²}` with
-- `c² = (1/σ) √(2/π)`.
private theorem gaussian_selfConv {σ : ℝ} (hσ : 0 < σ) :
    ∃ B : ℝ → ℝ, (∀ z z' : ℝ, Integrable fun t => B (z - t) * B (z' - t)) ∧
      ∀ z z' : ℝ, exp (-(z - z') ^ 2 / (2 * σ ^ 2)) = ∫ t, B (z - t) * B (z' - t) := by
  have hc : 0 ≤ (σ * √(π / 2))⁻¹ := inv_nonneg.2 (by positivity)
  have hprod : ∀ z z' t : ℝ, √(σ * √(π / 2))⁻¹ * exp (-(z - t) ^ 2 / σ ^ 2) *
      (√(σ * √(π / 2))⁻¹ * exp (-(z' - t) ^ 2 / σ ^ 2)) =
        (σ * √(π / 2))⁻¹ * (exp (-(z - t) ^ 2 / σ ^ 2) * exp (-(z' - t) ^ 2 / σ ^ 2)) := by
    intro z z' t
    rw [mul_mul_mul_comm, ← sqrt_mul hc, sqrt_mul_self hc]
  refine ⟨fun t => √(σ * √(π / 2))⁻¹ * exp (-t ^ 2 / σ ^ 2), fun z z' => ?_, fun z z' => ?_⟩
  · simp only [hprod, gaussian_mul_eq σ z z' _ hσ.ne', ← mul_assoc]
    exact ((integrable_exp_neg_mul_sq (by positivity)).comp_sub_right _).const_mul _
  · simp only [hprod]
    rw [integral_const_mul, integral_gaussian_mul_gaussian hσ]
    field_simp

private theorem isPosDefKernel_gaussian {σ : ℝ} (hσ : 0 < σ) :
    IsPosDefKernel fun z z' : ℝ => exp (-(z - z') ^ 2 / (2 * σ ^ 2)) := by
  obtain ⟨B, hB, hA⟩ := gaussian_selfConv hσ
  exact isPosDefKernel_of_selfConv (A := fun w => exp (-w ^ 2 / (2 * σ ^ 2))) hB hA

-- The Gaussian RBF kernel on `ℝ^ι` is the product over the coordinates of Gaussian kernels on
-- `ℝ`, hence positive semi-definite.
private theorem isPosDefKernel_rbf {ι : Type*} [Fintype ι] {σ : ℝ} (hσ : 0 < σ) :
    IsPosDefKernel fun u v : EuclideanSpace ℝ ι => exp (-‖u - v‖ ^ 2 / (2 * σ ^ 2)) := by
  have h : (fun u v : EuclideanSpace ℝ ι => exp (-‖u - v‖ ^ 2 / (2 * σ ^ 2))) =
      fun u v => ∏ r, exp (-(u r - v r) ^ 2 / (2 * σ ^ 2)) := by
    ext u v
    rw [EuclideanSpace.real_norm_sq_eq, ← exp_sum]
    congr 1
    rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
    simp
  rw [h]
  exact isPosDefKernel_prod _ fun r _ =>
    isPosDefKernel_comp (isPosDefKernel_gaussian hσ) fun u : EuclideanSpace ℝ ι => u r

/-! ### Positive semi-definiteness -/

-- The source's Theorem 1, on all strings.
theorem isPosDefKernel_substringPairKernel (L : ℕ) {A B : ℝ → ℝ}
    {K : (l : ℕ) → (Fin l → α) → (Fin l → α) → ℝ}
    (hK : ∀ l ∈ Finset.Icc 1 L, IsPosDefKernel (K l))
    (hB : ∀ z z' : ℝ, Integrable fun t => B (z - t) * B (z' - t))
    (hA : ∀ z z' : ℝ, A (z - z') = ∫ t, B (z - t) * B (z' - t)) :
    IsPosDefKernel (substringPairKernel L A K) := by
  have hP := isPosDefKernel_of_selfConv hB hA
  refine isPosDefKernel_sum (Finset.Icc 1 L) (k := fun l x x' =>
    ∑ i : Fin (x.length + 1 - l), ∑ j : Fin (x'.length + 1 - l),
      A (((i : ℕ) : ℝ) - (j : ℕ)) * K l (substringWindow x l i) (substringWindow x' l j))
    fun l hl => ?_
  have hG : IsPosDefKernel fun (p q : (Fin l → α) × ℝ) => A (p.2 - q.2) * K l p.1 q.1 :=
    isPosDefKernel_mul (isPosDefKernel_comp hP Prod.snd) (isPosDefKernel_comp (hK l hl) Prod.fst)
  exact isPosDefKernel_sum_sum hG (fun x : List α => x.length + 1 - l)
    (fun x i => (substringWindow x l i, ((i : ℕ) : ℝ)))

-- The GS kernel is the kernel of Theorem 1 with the two Gaussian factors.
theorem genericStringKernel_eq_substringPairKernel {d : ℕ} (ψ : α → EuclideanSpace ℝ (Fin d))
    (L : ℕ) (σp σc : ℝ) :
    genericStringKernel ψ L σp σc = substringPairKernel L (fun w => exp (-w ^ 2 / (2 * σp ^ 2)))
      (fun l y y' => exp (-‖concatEncoding ψ l y - concatEncoding ψ l y'‖ ^ 2 / (2 * σc ^ 2))) :=
  rfl

private theorem isPosDefKernel_genericStringKernel_all {d : ℕ} (ψ : α → EuclideanSpace ℝ (Fin d))
    (L : ℕ) {σp σc : ℝ} (hσp : 0 < σp) (hσc : 0 < σc) :
    IsPosDefKernel (genericStringKernel ψ L σp σc) := by
  obtain ⟨B, hB, hA⟩ := gaussian_selfConv hσp
  rw [genericStringKernel_eq_substringPairKernel]
  exact isPosDefKernel_substringPairKernel L
    (fun l _ => isPosDefKernel_comp (isPosDefKernel_rbf hσc) (concatEncoding ψ l)) hB hA

-- Kernel ridge regression: `K + C⁻¹ I` is invertible, and `(K + C⁻¹ I)⁻¹ e` is the only solution
-- of `(K + C⁻¹ I) α = e`.
private theorem kernelRidge {X : Type*} {k : X → X → ℝ} (hk : IsPosDefKernel k) {m : ℕ}
    (xs : Fin m → X) (e : Fin m → ℝ) {C : ℝ} (hC : 0 < C) :
    IsUnit (kernelMatrix k xs xs + C⁻¹ • 1).det ∧
      ∀ a : Fin m → ℝ, (kernelMatrix k xs xs + C⁻¹ • 1) *ᵥ a = e ↔
        a = (kernelMatrix k xs xs + C⁻¹ • 1)⁻¹ *ᵥ e := by
  have hdet := isUnit_det_kernelMatrix_add k xs (hk m xs) (inv_pos.2 hC)
  refine ⟨hdet, fun a => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-! ### Computation -/

theorem concatEncoding_apply {d : ℕ} (ψ : α → EuclideanSpace ℝ (Fin d)) (l : ℕ) (y : Fin l → α)
    (k : Fin l) (p : Fin d) : concatEncoding ψ l y (finProdFinEquiv (k, p)) = ψ (y k) p := by
  change ψ (y (finProdFinEquiv.symm (finProdFinEquiv (k, p))).1)
    (finProdFinEquiv.symm (finProdFinEquiv (k, p))).2 = ψ (y k) p
  rw [Equiv.symm_apply_apply]

theorem norm_concatEncoding_sub_sq {d : ℕ} (ψ : α → EuclideanSpace ℝ (Fin d)) (l : ℕ)
    (y y' : Fin l → α) :
    ‖concatEncoding ψ l y - concatEncoding ψ l y'‖ ^ 2 = ∑ k, ‖ψ (y k) - ψ (y' k)‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [concatEncoding, WithLp.ofLp_sub, Pi.sub_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp [EuclideanSpace.real_norm_sq_eq]

private theorem take_zipWith_eq_ofFn (E : α → α → ℝ) (x x' : List α) (l i j : ℕ)
    (hi : i + l ≤ x.length) (hj : j + l ≤ x'.length) :
    (List.zipWith E (x.drop i) (x'.drop j)).take l =
      List.ofFn fun k : Fin l => E (x[i + k]'(by omega)) (x'[j + k]'(by omega)) := by
  apply List.ext_getElem
  · simp
    omega
  · intro n h1 h2
    simp [List.getElem_take, List.getElem_zipWith, List.getElem_drop]

theorem genericStringKernel_eq_sum_range {d : ℕ} (ψ : α → EuclideanSpace ℝ (Fin d)) (L : ℕ)
    (σp σc : ℝ) (x x' : List α) :
    genericStringKernel ψ L σp σc x x' =
      ∑ i ∈ Finset.range (x.length + 1), ∑ j ∈ Finset.range (x'.length + 1),
        exp (-((i : ℝ) - j) ^ 2 / (2 * σp ^ 2)) *
          ∑ l ∈ Finset.Icc 1 (min L (min (x.length - i) (x'.length - j))),
            exp (-((List.zipWith (fun a a' => ‖ψ a - ψ a'‖ ^ 2) (x.drop i) (x'.drop j)).take
              l).sum / (2 * σc ^ 2)) := by
  set E : α → α → ℝ := fun a a' => ‖ψ a - ψ a'‖ ^ 2
  set F : ℕ → ℕ → ℕ → ℝ := fun i j l => exp (-((i : ℝ) - j) ^ 2 / (2 * σp ^ 2)) *
    exp (-((List.zipWith E (x.drop i) (x'.drop j)).take l).sum / (2 * σc ^ 2)) with hF
  have h1 : genericStringKernel ψ L σp σc x x' =
      ∑ l ∈ Finset.Icc 1 L, ∑ i ∈ Finset.range (x.length + 1 - l),
        ∑ j ∈ Finset.range (x'.length + 1 - l), F i j l := by
    unfold genericStringKernel
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range (x'.length + 1 - l), F i j l)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun j => F i j l)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi := i.2
    have hj := j.2
    simp only [F]
    rw [norm_concatEncoding_sub_sq, take_zipWith_eq_ofFn E x x' l i j (by omega) (by omega),
      List.sum_ofFn]
    rfl
  rw [h1, Finset.sum_comm' (t' := Finset.range (x.length + 1))
    (s' := fun i => Finset.Icc 1 (min L (x.length - i)))]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm' (t' := Finset.range (x'.length + 1))
      (s' := fun j => Finset.Icc 1 (min L (min (x.length - i) (x'.length - j))))]
    · exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    · intro l j
      simp only [Finset.mem_Icc, Finset.mem_range]
      omega
  · intro l i
    simp only [Finset.mem_Icc, Finset.mem_range]
    omega

-- The inner loop: from `(t₀, s₀)`, the running product ends at `t₀ e^{-(e_1 + ⋯ + e_n)/c}` and
-- the sum gains `t₀ ∑_{l=1}^{n} e^{-(e_1 + ⋯ + e_l)/c}`, in `n` operations.
private theorem foldlM_accum {β : Type*} (F : ℝ × ℝ → β → TimeM ℕ (ℝ × ℝ)) (e : β → ℝ) (c : ℝ)
    (hF : ∀ s p, F s p = ⟨(s.1 * exp (-e p / c), s.2 + s.1 * exp (-e p / c)), 1⟩)
    (ps : List β) (t₀ s₀ : ℝ) :
    ps.foldlM F (t₀, s₀) =
      ⟨(t₀ * exp (-(ps.map e).sum / c),
        s₀ + t₀ * ∑ l ∈ Finset.range ps.length, exp (-((ps.map e).take (l + 1)).sum / c)),
        ps.length⟩ := by
  induction ps generalizing t₀ s₀ with
  | nil => ext <;> simp
  | cons p ps ih =>
    rw [List.foldlM_cons, hF]
    ext
    · simp only [TimeM.ret_bind, ih, List.map_cons, List.sum_cons, mul_assoc, ← exp_add]
      congr 2
      ring
    · simp only [TimeM.ret_bind, ih, List.map_cons, List.length_cons, Finset.sum_range_succ',
        List.take_succ_cons, List.sum_cons, List.take_zero, List.sum_nil, add_zero]
      have h : ∀ l, exp (-(e p + ((ps.map e).take (l + 1)).sum) / c) =
          exp (-e p / c) * exp (-((ps.map e).take (l + 1)).sum / c) := by
        intro l
        rw [← exp_add]
        congr 1
        ring
      simp only [h, ← Finset.mul_sum]
      ring
    · simp only [TimeM.time_bind, ih, List.length_cons]
      ring

-- An outer loop that adds `v x` at cost `τ x` for each element.
private theorem foldlM_sum {β : Type*} (F : ℝ → β → TimeM ℕ ℝ) (v : β → ℝ) (τ : β → ℕ)
    (hF : ∀ a x, F a x = ⟨a + v x, τ x⟩) (L : List β) (a : ℝ) :
    L.foldlM F a = ⟨a + (L.map v).sum, (L.map τ).sum⟩ := by
  induction L generalizing a with
  | nil => ext <;> simp
  | cons x L ih =>
    rw [List.foldlM_cons, hF]
    ext
    · simp [ih, add_assoc]
    · simp [ih]

private theorem sum_map_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]

theorem genericStringKernelTimed_eq (E : α → α → ℝ) (L : ℕ) (σp σc : ℝ) (x x' : List α) :
    genericStringKernelTimed E L σp σc x x' =
      ⟨∑ i ∈ Finset.range (x.length + 1), ∑ j ∈ Finset.range (x'.length + 1),
          exp (-((i : ℝ) - j) ^ 2 / (2 * σp ^ 2)) *
            ∑ l ∈ Finset.Icc 1 (min L (min (x.length - i) (x'.length - j))),
              exp (-((List.zipWith E (x.drop i) (x'.drop j)).take l).sum / (2 * σc ^ 2)),
        ∑ i ∈ Finset.range (x.length + 1), ∑ j ∈ Finset.range (x'.length + 1),
          min L (min (x.length - i) (x'.length - j))⟩ := by
  have hlen : ∀ i j, ((List.zip (x.drop i) (x'.drop j)).take L).length =
      min L (min (x.length - i) (x'.length - j)) := by
    intro i j
    simp
  have hB : ∀ i j, ∑ l ∈ Finset.range ((List.zip (x.drop i) (x'.drop j)).take L).length,
      exp (-((((List.zip (x.drop i) (x'.drop j)).take L).map fun p => E p.1 p.2).take
        (l + 1)).sum / (2 * σc ^ 2)) =
      ∑ l ∈ Finset.Icc 1 (min L (min (x.length - i) (x'.length - j))),
        exp (-((List.zipWith E (x.drop i) (x'.drop j)).take l).sum / (2 * σc ^ 2)) := by
    intro i j
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, hlen]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    rw [add_comm 1 l, List.map_take, List.map_zip_eq_zipWith, List.take_take,
      min_eq_left (by omega)]
    rfl
  unfold genericStringKernelTimed
  rw [foldlM_sum _ (fun i : ℕ => ∑ j ∈ Finset.range (x'.length + 1),
      exp (-((i : ℝ) - j) ^ 2 / (2 * σp ^ 2)) *
        ∑ l ∈ Finset.Icc 1 (min L (min (x.length - i) (x'.length - j))),
          exp (-((List.zipWith E (x.drop i) (x'.drop j)).take l).sum / (2 * σc ^ 2)))
    (fun i : ℕ => ∑ j ∈ Finset.range (x'.length + 1), min L (min (x.length - i) (x'.length - j)))]
  · rw [sum_map_range, sum_map_range, zero_add]
  · intro acc i
    rw [foldlM_sum _ (fun j : ℕ => exp (-((i : ℝ) - j) ^ 2 / (2 * σp ^ 2)) *
        ∑ l ∈ Finset.Icc 1 (min L (min (x.length - i) (x'.length - j))),
          exp (-((List.zipWith E (x.drop i) (x'.drop j)).take l).sum / (2 * σc ^ 2)))
      (fun j : ℕ => min L (min (x.length - i) (x'.length - j)))]
    · rw [sum_map_range, sum_map_range]
    · intro acc j
      rw [foldlM_accum (e := fun p => E p.1 p.2) (c := 2 * σc ^ 2)]
      · ext
        · simp only [TimeM.ret_bind, TimeM.ret_pure, one_mul, zero_add]
          rw [hB]
        · simp only [TimeM.time_bind, TimeM.time_pure, add_zero, hlen]
      · intro s p
        rfl

-- The cost: the cells `i = |x|` and `j = |x'|` cost nothing, and the others at most `L` each.
private theorem sum_min_le (L n n' : ℕ) :
    ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n' + 1), min L (min (n - i) (n' - j)) ≤
      L * n * n' := by
  rw [Finset.sum_range_succ]
  simp only [Nat.sub_self, Nat.zero_min, Nat.min_zero, Finset.sum_const_zero, add_zero]
  calc ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (n' + 1), min L (min (n - i) (n' - j))
      = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n', min L (min (n - i) (n' - j)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_range_succ]
        simp
    _ ≤ ∑ _i ∈ Finset.range n, ∑ _j ∈ Finset.range n', L :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => min_le_left _ _
    _ = L * n * n' := by
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
        ring

/-! ### The main theorem -/

/-- **Positive semi-definiteness of the generic string kernel.** Let `α` be an alphabet (any
type), `ψ : α → ℝ^d` an encoding of letters, `L` a maximal substring length and `σp, σc > 0`.
Strings are lists over `α`, with positions counted from `0`: `x_{i+1..i+l}` is the word of the `l`
letters of `x` from position `i` on, for `i ≤ |x| - l`, and `ψ_l(y) ∈ ℝ^{ld}` is the
concatenation of `ψ(y_1), …, ψ(y_l)`. A kernel is symmetric positive semi-definite
(`IsPosDefKernel`) when all its kernel matrices are symmetric positive semidefinite. Write
`GS = genericStringKernel ψ L σp σc` and `E(a, a') = ‖ψ(a) - ψ(a')‖²`. Then:

1. (Theorem 1 of the source) let `K_l` be a symmetric positive semi-definite kernel on the words
   of length `l` for each `1 ≤ l ≤ L`, and let `A, B : ℝ → ℝ` be such that, for all real
   `z, z'`, `t ↦ B(z - t) B(z' - t)` is Lebesgue integrable and
   `A(z - z') = ∫ B(z - t) B(z' - t) dt` over `ℝ`; then the kernel `substringPairKernel L A K`,
   `K(x, x') = ∑_{l=1}^{L} ∑_{i=0}^{|x|-l} ∑_{j=0}^{|x'|-l} A(i - j) K_l(u_i, u'_j)` with
   `u_i = x_{i+1..i+l}` and `u'_j = x'_{j+1..j+l}`, is symmetric positive semi-definite on the
   strings of length at least `L` (the integrability hypothesis, which makes the integrals exist,
   is not in the source);
2. `GS` is symmetric positive semi-definite on all strings;
3. there are a real Hilbert space `H` and a map `φ` from the strings to `H` with
   `GS(x, x') = ⟪φ(x), φ(x')⟫` for all strings `x, x'`;
4. kernel ridge regression: for strings `x_1, …, x_m`, targets `e ∈ ℝ^m` and `C > 0`, with
   `K = (GS(x_a, x_b))_{a,b}` the kernel matrix, the matrix `K + I/C` has a nonzero
   determinant, and `α ∈ ℝ^m` solves `(K + I/C) α = e` if and only if `α = (K + I/C)⁻¹ e`:
   the solution `α = (K + I/C)⁻¹ e` exists and is unique;
5. `‖ψ_l(y) - ψ_l(y')‖² = ∑_{k=1}^{l} E(y_k, y'_k)` for all words `y, y'` of length `l`;
6. `GS(x, x') = ∑_{i=0}^{|x|} ∑_{j=0}^{|x'|} e^{-(i-j)²/(2σp²)} B_{i,j}` for all strings `x, x'`,
   where `B_{i,j} = ∑_{l=1}^{min(L, |x|-i, |x'|-j)} e^{-S_l/(2σc²)}` and
   `S_l = ∑_{k=1}^{l} E(x_{i+k}, x'_{j+k})` is the sum of the first `l` entries of the list of the
   `E(x_{i+k}, x'_{j+k})`, `k ≥ 1` (`List.zipWith E (x.drop i) (x'.drop j)`);
7. the incremental computation, in Cslib's cost monad `TimeM` (`genericStringKernelTimed`): for
   each cell `(i, j)`, `0 ≤ i ≤ |x|`, `0 ≤ j ≤ |x'|`, it runs over the first
   `min(L, |x| - i, |x'| - j)` letter pairs `(x_{i+k}, x'_{j+k})`, multiplies a running product
   `t`, started at `1`, by `e^{-E(x_{i+k}, x'_{j+k})/(2σc²)}` and adds `t` to `B_{i,j}`, charging
   one operation per pair and nothing else; then it adds `e^{-(i-j)²/(2σp²)} B_{i,j}` to the
   total. It returns `GS(x, x')` with exactly
   `∑_{i=0}^{|x|} ∑_{j=0}^{|x'|} min(L, |x| - i, |x'| - j)` operations, at most `L |x| |x'|`:
   at most `L` for each `B_{i,j}`. The count covers the inner sums only; the
   `(|x| + 1)(|x'| + 1)` cells themselves are not charged.

Source: S. Giguère, M. Marchand, F. Laviolette, A. Drouin and J. Corbeil, *Learning a
peptide-protein binding affinity predictor with kernel ridge regression*, BMC Bioinformatics 14
(2013), 82: Theorem 1 and its proof in Additional file 1 (item 1; neither states the
integrability hypothesis); the paragraph after Theorem 1, which derives item 2 from it on the
strings of length at least `L`, on which Eq. (4) defines the kernel; the paragraph before the
subsection of Theorem 1, which states item 3 for each finite sequence;
Eq. (1) and the remark after it that `K + I/C` is invertible when `K` is symmetric positive
semi-definite and `C > 0` (item 4); Eq. (5) (item 5); Eqs. (6)–(9) (item 6); and Eqs. (10)–(11)
with `O(L)` operations for each `B_{i,j}` (item 7). The cost model of item 7 is not in the
source. -/
theorem isPosDefKernel_genericStringKernel {d : ℕ} (ψ : α → EuclideanSpace ℝ (Fin d)) (L : ℕ)
    {σp σc : ℝ} (hσp : 0 < σp) (hσc : 0 < σc) :
    (∀ (A B : ℝ → ℝ) (K : (l : ℕ) → (Fin l → α) → (Fin l → α) → ℝ),
      (∀ l ∈ Finset.Icc 1 L, IsPosDefKernel (K l)) →
      (∀ z z' : ℝ, Integrable fun t => B (z - t) * B (z' - t)) →
      (∀ z z' : ℝ, A (z - z') = ∫ t, B (z - t) * B (z' - t)) →
      IsPosDefKernel fun x x' : {x : List α // L ≤ x.length} => substringPairKernel L A K x x') ∧
    IsPosDefKernel (genericStringKernel ψ L σp σc) ∧
    (∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (φ : List α → H), ∀ x x' : List α, genericStringKernel ψ L σp σc x x' = ⟪φ x, φ x'⟫) ∧
    (∀ (m : ℕ) (xs : Fin m → List α) (e : Fin m → ℝ) (C : ℝ), 0 < C →
      IsUnit (kernelMatrix (genericStringKernel ψ L σp σc) xs xs + C⁻¹ • 1).det ∧
      ∀ a : Fin m → ℝ, (kernelMatrix (genericStringKernel ψ L σp σc) xs xs + C⁻¹ • 1) *ᵥ a = e ↔
        a = (kernelMatrix (genericStringKernel ψ L σp σc) xs xs + C⁻¹ • 1)⁻¹ *ᵥ e) ∧
    (∀ (l : ℕ) (y y' : Fin l → α),
      ‖concatEncoding ψ l y - concatEncoding ψ l y'‖ ^ 2 = ∑ k, ‖ψ (y k) - ψ (y' k)‖ ^ 2) ∧
    (∀ x x' : List α, genericStringKernel ψ L σp σc x x' =
      ∑ i ∈ Finset.range (x.length + 1), ∑ j ∈ Finset.range (x'.length + 1),
        exp (-((i : ℝ) - j) ^ 2 / (2 * σp ^ 2)) *
          ∑ l ∈ Finset.Icc 1 (min L (min (x.length - i) (x'.length - j))),
            exp (-((List.zipWith (fun a a' => ‖ψ a - ψ a'‖ ^ 2) (x.drop i) (x'.drop j)).take
              l).sum / (2 * σc ^ 2))) ∧
    ∀ x x' : List α,
      genericStringKernelTimed (fun a a' => ‖ψ a - ψ a'‖ ^ 2) L σp σc x x' =
        ⟨genericStringKernel ψ L σp σc x x',
          ∑ i ∈ Finset.range (x.length + 1), ∑ j ∈ Finset.range (x'.length + 1),
            min L (min (x.length - i) (x'.length - j))⟩ ∧
      ∑ i ∈ Finset.range (x.length + 1), ∑ j ∈ Finset.range (x'.length + 1),
        min L (min (x.length - i) (x'.length - j)) ≤ L * x.length * x'.length := by
  have hGS := isPosDefKernel_genericStringKernel_all ψ L hσp hσc
  refine ⟨fun A B K hK hB hA => isPosDefKernel_comp (isPosDefKernel_substringPairKernel L hK hB hA)
      Subtype.val, hGS, exists_featureMap_of_isPosDefKernel hGS,
    fun m xs e C hC => kernelRidge hGS xs e hC, norm_concatEncoding_sub_sq ψ,
    genericStringKernel_eq_sum_range ψ L σp σc, fun x x' => ⟨?_, sum_min_le L _ _⟩⟩
  rw [genericStringKernelTimed_eq, genericStringKernel_eq_sum_range]

end Cslib.Bioinformatics.StringKernels
