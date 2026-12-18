/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Quantum.BernsteinVazirani

/-! # The coherent branch state in Simon's two-to-one experiment -/

@[expose] public section

namespace Cslib.SimonFiber

open Cslib.BernsteinVazirani Matrix Finset

variable {n : ℕ} {Y : Type*} [DecidableEq Y]
local notation "Bits" => Fin n → ZMod 2

/-- **Unnormalized first register for an observed function value.**
Start with a uniform superposition of $n$ bits with a label register holding $f(z)$. Retain
only terms whose label is $y$. At each retained position the amplitude is $1/\sqrt{2^n}$;
other positions have zero amplitude. No promise is needed to define this projection, and an
unattained label yields the zero vector.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
web draft of 8 January 2007, §20.6.1, equations (1)–(2), p. 421. The source suppresses the
normalizing factor and measures a label already present. Here the projected vector retains it. -/
noncomputable def labelBranch (f : Bits → Y) (y : Y) (z : Bits) : ℂ :=
  if f z = y then hadamardScale n else 0

private theorem two_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by decide +revert

private theorem sign_sq (b : ZMod 2) : Complex.normSq (signOfBit b) = 1 := by
  rcases two_cases b with h | h <;> simp [h, signOfBit]

private theorem scale_sq (n : ℕ) : Complex.normSq (hadamardScale n) = (2 ^ n : ℝ)⁻¹ := by
  rw [hadamardScale, Complex.normSq_inv, Complex.normSq_ofReal, Real.mul_self_sqrt (by positivity)]

private theorem pair_ne {a : Bits} (ha : a ≠ 0) (x : Bits) : x ≠ x + a := by
  intro he
  exact ha (add_left_cancel (show x + a = x + 0 by simpa using he.symm))

private theorem branch_pair (f : Bits → Y) {a : Bits} (ha : a ≠ 0)
    (hf : ∀ z x, f z = f x ↔ z = x ∨ z = x + a) (x : Bits) (c : ℂ) :
    (fun z => if f z = f x then c else 0) = Pi.single x c + Pi.single (x + a) c := by
  funext z
  have hne := pair_ne ha x
  by_cases h₁ : z = x <;> by_cases h₂ : z = x + a <;> simp_all

/-- **Probability and normalization of a two-input measurement fiber.**
Suppose $a$ is a nonzero $n$-bit string and $f$ takes the same label at $x$ precisely at $x$ and
$x + a$, with addition bitwise modulo two, for every $x$. Observing $f(x)$ has probability
$2/2^n$. Dividing its projected first register by the square root of that probability gives
two equal amplitudes $1/\sqrt2$, one at each of those positions. Labels need only have decidable
equality; they need not themselves be bit strings.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
web draft of 8 January 2007, §20.6.1, equations (1)–(2), p. 421, displays the two-term state
up to scale after measuring the second register. Here both equal inputs and shifted partners
are included in the fiber promise, and the branch mass and normalization are explicit. -/
theorem project_and_normalize (f : Bits → Y) {a : Bits} (ha : a ≠ 0)
    (hf : ∀ z x, f z = f x ↔ z = x ∨ z = x + a) (x : Bits) :
    (∑ z, Complex.normSq (labelBranch f (f x) z)) = 2 / (2 : ℝ) ^ n ∧
    (fun z => labelBranch f (f x) z / (Real.sqrt (2 / (2 : ℝ) ^ n) : ℂ)) =
      Pi.single x ((Real.sqrt 2 : ℂ)⁻¹) + Pi.single (x + a) ((Real.sqrt 2 : ℂ)⁻¹) := by
  constructor
  · have hs (z : Bits) : Complex.normSq (labelBranch f (f x) z) =
        (if z = x then (2 ^ n : ℝ)⁻¹ else 0) + (if z = x + a then (2 ^ n : ℝ)⁻¹ else 0) := by
      have hne := pair_ne ha x
      by_cases h₁ : z = x <;> by_cases h₂ : z = x + a <;>
        simp_all [labelBranch, scale_sq]
    simp only [hs, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    ring
  · rw [← branch_pair f ha hf]
    funext z
    by_cases h : f z = f x
    · simp only [labelBranch, h, ite_true, hadamardScale, Real.sqrt_div (by norm_num : 0 ≤ (2:ℝ)),
        Complex.ofReal_div]
      have hpow : (Real.sqrt ((2:ℝ) ^ n) : ℂ) ≠ 0 := by
        exact_mod_cast (by positivity : Real.sqrt ((2:ℝ) ^ n) ≠ 0)
      field_simp
    · simp [labelBranch, h]

/-- **Signed Hadamard amplitudes after observing a Simon fiber.**
Given a nonzero hidden shift $a$ on the $n$-bit cube, assume $f$ has exactly the two preimages
$x$ and $x + a$ for the observed label $f(x)$, for each $x$. Apply the normalized Hadamard matrix
to the normalized branch. At a frequency $y$ with $y\cdot a=0$ the resulting amplitude is
$\sqrt{2}\,(-1)^{y\cdot x}/\sqrt{2^n}$; elsewhere it vanishes. Both dot products use binary
arithmetic. Thus the label-dependent sign is retained, not just the measured probability.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
web draft of 8 January 2007, §20.6.1, equation (3) and Figure 20.4, p. 422. The source
displays the signed sum up to normalization; here the input is the actual normalized projection
and the scalar and matrix action are kept throughout. -/
theorem hadamard_label_amplitude (f : Bits → Y) {a : Bits} (ha : a ≠ 0)
    (hf : ∀ z x, f z = f x ↔ z = x ∨ z = x + a) (x y : Bits) :
    (hadamard n *ᵥ (fun z => labelBranch f (f x) z / (Real.sqrt (2 / (2 : ℝ) ^ n) : ℂ))) y =
      if bitDot y a = 0 then (Real.sqrt 2 : ℂ) * hadamardScale n * signOfBit (bitDot y x)
      else 0 := by
  rw [(project_and_normalize f ha hf x).2, mulVec_add, mulVec_single, mulVec_single]
  change hadamard n y x * _ + hadamard n y (x + a) * _ = _
  rw [hadamard_apply, hadamard_apply, bitDot_add_right, signOfBit_add]
  have ht : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    norm_cast
    exact Real.mul_self_sqrt (by norm_num)
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
  rcases two_cases (bitDot y a) with h | h
  · simp [h, signOfBit_zero]
    field_simp
    linear_combination -hadamardScale n * signOfBit (bitDot y x) * ht
  · simp [h, signOfBit_one]

/-- **Born mass of an individual frequency on the observed branch.**
For a nonzero binary shift $a$ in width $n$, assume every fiber of $f$ through $x$ is exactly
$\{x,x+a\}$. Conditional on label $f(x)$, the squared magnitude at frequency $y$ after the
Hadamard transform is $2/2^n$ when $y\cdot a=0$ modulo two, and zero otherwise. Unlike the
signed amplitude, this value does not depend on the representative $x$.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
web draft of 8 January 2007, §20.6.1, equation (3) and the following paragraph, p. 422, give
uniform measurement on the perpendicular frequencies. Here the mass is obtained from the
squared magnitude of the normalized, branch-specific coefficient. -/
theorem label_frequency_mass (f : Bits → Y) {a : Bits} (ha : a ≠ 0)
    (hf : ∀ z x, f z = f x ↔ z = x ∨ z = x + a) (x y : Bits) :
    Complex.normSq ((hadamard n *ᵥ
      (fun z => labelBranch f (f x) z / (Real.sqrt (2 / (2 : ℝ)^n) : ℂ))) y) =
        if bitDot y a = 0 then 2 / (2 : ℝ)^n else 0 := by
  rw [hadamard_label_amplitude f ha hf]
  split_ifs <;> simp [Complex.normSq_mul, Complex.normSq_ofReal, Real.mul_self_sqrt,
    scale_sq, sign_sq, div_eq_mul_inv]

end Cslib.SimonFiber
