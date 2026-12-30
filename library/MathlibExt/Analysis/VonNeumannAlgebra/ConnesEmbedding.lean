/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.CStarAlgebra.IdealQuotient
public import MathlibExt.Analysis.VonNeumannAlgebra.Generated
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.lpSpace
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Order.Filter.Ultrafilter.Basic

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# The Connes embedding conjecture

This file states the Connes embedding conjecture: every finite von Neumann algebra on a separable
Hilbert space, with a faithful normal tracial state, embeds in a trace-preserving way into the
ultrapower of the hyperfinite `II₁` factor.

The conjecture is known to be false: it is refuted by Z. Ji, A. Natarajan, T. Vidick, J. Wright and
H. Yuen, *MIP\* = RE*, arXiv:2001.04383v4, abstract. As of 8 December 2026, the arXiv listing gives
the paper as accepted to Annals of Mathematics. This file states the conjecture as a proposition,
`ConnesEmbeddingConjecture`, and proves neither it nor its negation.

The tracial reduced power of a C*-algebra `A` with a tracial state `τ` along a filter `ω` on `ℕ` is
the quotient of the bounded sequences in `A` by the two-sided star ideal of the sequences `x` with
`τ (x n* x n) → 0` along `ω`. That these sequences form a two-sided star ideal, on which the trace
tends to zero, is proved here. Along an ultrafilter the reduced power is the tracial ultrapower,
whose trace takes the class of `x` to the limit of `τ (x n)` along `ω`. Along a general filter this
limit need not exist for every class, so trace preservation is stated on representatives: along `ω`,
`τ (x n)` tends to the trace of `b` for every bounded sequence `x` that represents the image of `b`.

## Main definitions

* `IsTracialState`: tracial states of a unital C*-algebra.
* `IsTracialState.nullSequences`: the ideal whose quotient is the tracial reduced power.
* `EmbedsInUltrapower`: trace-preserving embeddability into a tracial reduced power, which is the
  tracial ultrapower when the filter is an ultrafilter.
* `IsFaithfulNormalTracialState`: the traces of the conjecture.
* `IsHyperfiniteIIOneFactor`: hyperfinite `II₁` factors with their trace.
* `ConnesEmbeddingConjecture`: the conjecture.
* `HasMatrixMoments`: approximation of the moments of self-adjoint elements by those of matrices.

## References

* A. Connes, *Classification of injective factors. Cases II₁, II_∞, III_λ, λ ≠ 1*,
  Ann. of Math. 104 (1976), 73–115 (not read; unverified).
* N. Ozawa, *About the Connes embedding conjecture: algebraic approaches*,
  Jpn. J. Math. 8 (2013), 147–183, <https://doi.org/10.1007/s11537-013-1280-5>
  (not read; unverified).
* Z. Ji, A. Natarajan, T. Vidick, J. Wright and H. Yuen, *MIP\* = RE*, arXiv:2001.04383v4, abstract,
  <https://arxiv.org/abs/2001.04383v4>.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal ComplexOrder NonUnitalStarSubalgebra.Quotient

namespace MathlibExt.Analysis.VonNeumannAlgebra

section Ultrapower

variable {A : Type*} [CStarAlgebra A]

/-- **Tracial state.** Let `A` be a unital C*-algebra. A complex-linear functional `τ : A → ℂ` is a
tracial state if `τ(x* x) ≥ 0` for every `x ∈ A`, `τ(1) = 1`, and `τ(x y) = τ(y x)` for all
`x, y ∈ A`. -/
structure IsTracialState (τ : A →ₗ[ℂ] ℂ) : Prop where
  /-- `τ` is positive. -/
  map_star_mul_self_nonneg (x : A) : 0 ≤ τ (star x * x)
  /-- `τ` is normalized. -/
  map_one : τ 1 = 1
  /-- `τ` is a trace. -/
  map_mul_comm (x y : A) : τ (x * y) = τ (y * x)

namespace IsTracialState

variable {τ : A →ₗ[ℂ] ℂ} {ω : Filter ℕ}

/-- **Nonnegativity of a tracial state on squares.** Let `τ` be a tracial state of a unital
C*-algebra `A`. Then `Re τ(x* x) ≥ 0` for every `x ∈ A`. -/
theorem re_map_star_mul_self_nonneg (hτ : IsTracialState τ) (x : A) : 0 ≤ (τ (star x * x)).re :=
  (Complex.nonneg_iff.1 (hτ.map_star_mul_self_nonneg x)).1

/-- **Cauchy–Schwarz bound for a tracial state.** Let `τ` be a tracial state of a unital C*-algebra
`A`. Then `|τ(x)|² ≤ Re τ(x* x)` for every `x ∈ A`. -/
theorem norm_map_sq_le (hτ : IsTracialState τ) (x : A) : ‖τ x‖ ^ 2 ≤ (τ (star x * x)).re := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let f : A →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ τ fun a ha => by
    obtain ⟨c, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 ha
    exact hτ.map_star_mul_self_nonneg c
  have h : ‖τ (star 1 * x)‖ ^ 2 ≤ ‖τ (star 1 * 1)‖ * ‖τ (star x * x)‖ :=
    PositiveLinearMap.norm_map_star_mul_sq_le f 1 x
  rw [star_one, one_mul, one_mul, hτ.map_one, norm_one, one_mul] at h
  have h1 := congrArg Complex.re
    (Complex.eq_coe_norm_of_nonneg (hτ.map_star_mul_self_nonneg x))
  rw [Complex.ofReal_re] at h1
  rw [h1]
  exact h

/-- **Tracial state on the square of a sum.** Let `τ` be a tracial state of a unital C*-algebra `A`.
Then `Re τ((x + y)* (x + y)) ≤ 2 Re τ(x* x) + 2 Re τ(y* y)` for all `x, y ∈ A`. -/
theorem re_map_star_add_mul_add_le (hτ : IsTracialState τ) (x y : A) :
    (τ (star (x + y) * (x + y))).re ≤
      2 * (τ (star x * x)).re + 2 * (τ (star y * y)).re := by
  have h : star (x + y) * (x + y) + star (x - y) * (x - y) =
      (star x * x + star x * x) + (star y * y + star y * y) := by
    rw [star_add, star_sub]
    noncomm_ring
  have h1 := congrArg (fun z => (τ z).re) h
  simp only [map_add, Complex.add_re] at h1
  have h2 := hτ.re_map_star_mul_self_nonneg (x - y)
  linarith

/-- **Tracial state on the square of a product.** Let `τ` be a tracial state of a unital C*-algebra
`A`. Then `Re τ((a x)* (a x)) ≤ ‖a‖² Re τ(x* x)` for all `a, x ∈ A`. -/
theorem re_map_star_mul_mul_le (hτ : IsTracialState τ) (a x : A) :
    (τ (star (a * x) * (a * x))).re ≤ ‖a‖ ^ 2 * (τ (star x * x)).re := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have h : star x * (star a * a) * x ≤ ‖star a * a‖ • (star x * x) :=
    CStarAlgebra.star_left_conjugate_le_norm_smul x (star a * a) (IsSelfAdjoint.star_mul_self a)
  obtain ⟨c, hc⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (sub_nonneg.2 h)
  have h0 := hτ.re_map_star_mul_self_nonneg c
  rw [← hc, map_sub, LinearMap.map_smul_of_tower, Complex.sub_re, Complex.smul_re,
    CStarRing.norm_star_mul_self, smul_eq_mul] at h0
  have h1 : star (a * x) * (a * x) = star x * (star a * a) * x := by
    simp only [star_mul, mul_assoc]
  rw [h1, sq]
  linarith

/-- **Trace of squares tending to zero, by real parts.** Let `τ` be a tracial state of a unital
C*-algebra `A`, let `ω` be a filter on `ℕ`, and let `x = (x₀, x₁, …)` be a sequence in `A`, not
assumed to be bounded. Then `τ(xₙ* xₙ) → 0` along `ω` if and only if `Re τ(xₙ* xₙ) → 0` along
`ω`. -/
theorem tendsto_zero_iff_re (hτ : IsTracialState τ) {x : ℕ → A} :
    Tendsto (fun n => τ (star (x n) * x n)) ω (𝓝 0) ↔
      Tendsto (fun n => (τ (star (x n) * x n)).re) ω (𝓝 0) := by
  constructor
  · intro h
    have h1 := (Complex.continuous_re.tendsto 0).comp h
    rw [Complex.zero_re] at h1
    exact h1
  · intro h
    have h1 := (Complex.continuous_ofReal.tendsto 0).comp h
    rw [Complex.ofReal_zero] at h1
    refine h1.congr fun n => ?_
    apply Complex.ext
    · simp
    · simpa using (Complex.nonneg_iff.1 (hτ.map_star_mul_self_nonneg (x n))).2

/-- **The trace tends to zero when the trace of the squares does.** Let `τ` be a tracial state of a
unital C*-algebra `A`, let `ω` be a filter on `ℕ`, and let `x = (x₀, x₁, …)` be a sequence in `A`,
not assumed to be bounded. If `τ(xₙ* xₙ) → 0` along `ω`, then `τ(xₙ) → 0` along `ω`. -/
theorem tendsto_map_zero (hτ : IsTracialState τ) {x : ℕ → A}
    (hx : Tendsto (fun n => τ (star (x n) * x n)) ω (𝓝 0)) :
    Tendsto (fun n => τ (x n)) ω (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := (Real.continuous_sqrt.tendsto 0).comp (hτ.tendsto_zero_iff_re.1 hx)
  rw [Real.sqrt_zero] at h
  exact squeeze_zero (fun n => norm_nonneg _)
    (fun n => Real.le_sqrt_of_sq_le (hτ.norm_map_sq_le (x n))) h

/-- **Sums of sequences whose squares have trace tending to zero.** Let `τ` be a tracial state of a
unital C*-algebra `A`, let `ω` be a filter on `ℕ`, and let `x = (x₀, x₁, …)` and `y = (y₀, y₁, …)`
be sequences in `A`, not assumed to be bounded. If `τ(xₙ* xₙ) → 0` and `τ(yₙ* yₙ) → 0` along `ω`,
then `τ((xₙ + yₙ)* (xₙ + yₙ)) → 0` along `ω`. -/
theorem tendsto_add (hτ : IsTracialState τ) {x y : ℕ → A}
    (hx : Tendsto (fun n => τ (star (x n) * x n)) ω (𝓝 0))
    (hy : Tendsto (fun n => τ (star (y n) * y n)) ω (𝓝 0)) :
    Tendsto (fun n => τ (star (x n + y n) * (x n + y n))) ω (𝓝 0) := by
  have hsum := ((hτ.tendsto_zero_iff_re.1 hx).const_mul 2).add
    ((hτ.tendsto_zero_iff_re.1 hy).const_mul 2)
  rw [mul_zero, add_zero] at hsum
  exact (hτ.tendsto_zero_iff_re (x := fun n => x n + y n)).2
    (squeeze_zero (fun n => hτ.re_map_star_mul_self_nonneg _)
      (fun n => hτ.re_map_star_add_mul_add_le (x n) (y n)) hsum)

/-- **Bounded left multiples of sequences whose squares have trace tending to zero.** Let `τ` be a
tracial state of a unital C*-algebra `A`, let `ω` be a filter on `ℕ`, and let `a = (a₀, a₁, …)` and
`x = (x₀, x₁, …)` be sequences in `A` such that, for some real number `C`, `‖aₙ‖ ≤ C` for every `n`.
The sequence `x` is not assumed to be bounded. If `τ(xₙ* xₙ) → 0` along `ω`, then
`τ((aₙ xₙ)* (aₙ xₙ)) → 0` along `ω`. -/
theorem tendsto_mul (hτ : IsTracialState τ) {a x : ℕ → A} {C : ℝ} (ha : ∀ n, ‖a n‖ ≤ C)
    (hx : Tendsto (fun n => τ (star (x n) * x n)) ω (𝓝 0)) :
    Tendsto (fun n => τ (star (a n * x n) * (a n * x n))) ω (𝓝 0) := by
  have hmul := (hτ.tendsto_zero_iff_re.1 hx).const_mul (C ^ 2)
  rw [mul_zero] at hmul
  refine (hτ.tendsto_zero_iff_re (x := fun n => a n * x n)).2
    (squeeze_zero (fun n => hτ.re_map_star_mul_self_nonneg _) (fun n => ?_) hmul)
  exact (hτ.re_map_star_mul_mul_le (a n) (x n)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha n) 2)
      (hτ.re_map_star_mul_self_nonneg _))

/-- **Adjoints of sequences whose squares have trace tending to zero.** Let `τ` be a tracial state
of a unital C*-algebra `A`, let `ω` be a filter on `ℕ`, and let `x = (x₀, x₁, …)` be a sequence in
`A`, not assumed to be bounded. If `τ(xₙ* xₙ) → 0` along `ω`, then `τ((xₙ*)* xₙ*) → 0` along `ω`. -/
theorem tendsto_star (hτ : IsTracialState τ) {x : ℕ → A}
    (hx : Tendsto (fun n => τ (star (x n) * x n)) ω (𝓝 0)) :
    Tendsto (fun n => τ (star (star (x n)) * star (x n))) ω (𝓝 0) :=
  hx.congr fun n => by rw [star_star, hτ.map_mul_comm]

/-- **Scalar multiples of sequences whose squares have values tending to zero.** Let `A` be a unital
C*-algebra, `τ : A → ℂ` a complex-linear functional, not assumed to be a tracial state, `ω` a filter
on `ℕ`, `c` a complex number, and `x = (x₀, x₁, …)` a sequence in `A`, not assumed to be bounded. If
`τ(xₙ* xₙ) → 0` along `ω`, then `τ((c xₙ)* (c xₙ)) → 0` along `ω`. -/
theorem tendsto_smul (c : ℂ) {x : ℕ → A}
    (hx : Tendsto (fun n => τ (star (x n) * x n)) ω (𝓝 0)) :
    Tendsto (fun n => τ (star (c • x n) * (c • x n))) ω (𝓝 0) := by
  have hc := hx.const_mul (star c * c)
  rw [mul_zero] at hc
  exact hc.congr fun n => by rw [star_smul, smul_mul_smul_comm, map_smul, smul_eq_mul]

/-- **Trace-null sequences.** Let `τ` be a tracial state of a unital C*-algebra `A` and let `ω` be a
filter on `ℕ`. The bounded sequences `x = (x₀, x₁, …)` in `A` with `τ(xₙ* xₙ) → 0` along `ω` form a
complex star subalgebra of the C*-algebra `ℓ^∞(ℕ, A)` of bounded sequences. It is a two-sided ideal.
The quotient by it is the tracial reduced power of `A` along `ω`, called the tracial ultrapower
`A^ω` when `ω` is an ultrafilter. -/
def nullSequences (hτ : IsTracialState τ) (ω : Filter ℕ) :
    NonUnitalStarSubalgebra ℂ (lp (fun _ : ℕ => A) ∞) where
  carrier := {x | Tendsto (fun n => τ (star (x n) * x n)) ω (𝓝 0)}
  add_mem' hx hy := hτ.tendsto_add hx hy
  zero_mem' := by
    change Tendsto (fun _ : ℕ => τ (star (0 : A) * 0)) ω (𝓝 0)
    rw [mul_zero, map_zero]
    exact tendsto_const_nhds
  mul_mem' {a _} _ hx := hτ.tendsto_mul (lp.norm_apply_le_norm ENNReal.top_ne_zero a) hx
  smul_mem' c _ hx := tendsto_smul c hx
  star_mem' hx := hτ.tendsto_star hx

/-- **Membership in the ideal of trace-null sequences.** Let `τ` be a tracial state of a unital
C*-algebra `A` and let `ω` be a filter on `ℕ`. A bounded sequence `x = (x₀, x₁, …)` in `A` belongs
to the ideal of trace-null sequences of `τ` along `ω` if and only if `τ(xₙ* xₙ) → 0` along `ω`. -/
theorem mem_nullSequences_iff (hτ : IsTracialState τ) {x : lp (fun _ : ℕ => A) ∞} :
    x ∈ hτ.nullSequences ω ↔ Tendsto (fun n => τ (star (x n) * x n)) ω (𝓝 0) :=
  Iff.rfl

/-- **Trace-null sequences absorb left multiplication.** Let `τ` be a tracial state of a unital
C*-algebra `A` and let `ω` be a filter on `ℕ`. If `a` and `x` are bounded sequences in `A` and
`τ(xₙ* xₙ) → 0` along `ω`, then the termwise product `a x = (a₀ x₀, a₁ x₁, …)` belongs to the ideal
of trace-null sequences of `τ` along `ω`. -/
theorem mul_mem_nullSequences (hτ : IsTracialState τ) (a : lp (fun _ : ℕ => A) ∞)
    {x : lp (fun _ : ℕ => A) ∞} (hx : x ∈ hτ.nullSequences ω) : a * x ∈ hτ.nullSequences ω :=
  hτ.tendsto_mul (lp.norm_apply_le_norm ENNReal.top_ne_zero a) hx

/-- **Trace-null sequences form a two-sided ideal.** Let `τ` be a tracial state of a unital
C*-algebra `A` and let `ω` be a filter on `ℕ`. If `x` is a bounded sequence in `A` with
`τ(xₙ* xₙ) → 0` along `ω`, then, for every bounded sequence `a` in `A`, the termwise products `a x`
and `x a` belong to the ideal of trace-null sequences of `τ` along `ω`. -/
instance instIsTwoSidedNullSequences (hτ : IsTracialState τ) :
    (hτ.nullSequences ω).IsTwoSided where
  mul_mem_left a _ hx := hτ.mul_mem_nullSequences a hx
  mul_mem_right hx a := by
    have h := star_mem (hτ.mul_mem_nullSequences (star a) (star_mem hx))
    rwa [star_mul, star_star, star_star] at h

end IsTracialState

/-- **Trace-preserving embedding into a tracial reduced power.** Let `A` be a unital C*-algebra with
a tracial state `τ`, let `ω` be a filter on `ℕ`, and let `Q` be the tracial reduced power of `A`
along `ω`: the quotient of the bounded sequences in `A` by the ideal of the sequences `x` with
`τ(xₙ* xₙ) → 0` along `ω`. A unital C*-algebra `B` with a linear functional `σ` embeds in `Q`,
preserving the trace, if there is an injective complex star-algebra homomorphism `Φ : B → Q` such
that `Φ(1)` is the unit of `Q` and, for every `b ∈ B` and every bounded sequence `x` in `A` that
represents `Φ(b)`, `τ(xₙ) → σ(b)` along `ω`.

If `ω` is an ultrafilter, `Q` is the tracial ultrapower `A^ω`, whose trace `τ_ω` takes the class of
`x` to the limit of `τ(xₙ)` along `ω`, and the last condition says that `τ_ω(Φ(b)) = σ(b)`. For a
general filter this limit need not exist for every class, and the condition concerns only the
representatives of the elements `Φ(b)`. -/
def EmbedsInUltrapower {B : Type*} [CStarAlgebra B] (σ : B →ₗ[ℂ] ℂ) {τ : A →ₗ[ℂ] ℂ}
    (hτ : IsTracialState τ) (ω : Filter ℕ) : Prop :=
  ∃ Φ : B →⋆ₙₐ[ℂ] (hτ.nullSequences ω).Quotient,
    Function.Injective Φ ∧ (∀ y, Φ 1 * y = y ∧ y * Φ 1 = y) ∧
      ∀ (b : B) (x : lp (fun _ : ℕ => A) ∞),
        NonUnitalStarSubalgebra.Quotient.mk (hτ.nullSequences ω) x = Φ b →
          Tendsto (fun n => τ (x n)) ω (𝓝 (σ b))

open scoped Matrix.Norms.L2Operator in
/-- **Approximation of moments by matrices.** Let `A` be a unital C*-algebra and `τ : A → ℂ` a
linear functional. The moments of `(A, τ)` are approximated by matrices if for all self-adjoint `x₁,
…, x_m ∈ A`, every `k ∈ ℕ` and every `ε > 0` there are `n ≥ 1` and self-adjoint `n × n` complex
matrices `X₁, …, X_m` with operator norms `‖X_i‖ ≤ ‖x_i‖` such that `|(1/n) Tr(X_{i₁} ⋯ X_{i_l}) -
τ(x_{i₁} ⋯ x_{i_l})| < ε` for all indices `i₁, …, i_l` with `l ≤ k`. -/
def HasMatrixMoments (τ : A →ₗ[ℂ] ℂ) : Prop :=
  ∀ (m : ℕ) (x : Fin m → A), (∀ i, IsSelfAdjoint (x i)) → ∀ (k : ℕ) (ε : ℝ), 0 < ε →
    ∃ (n : ℕ) (X : Fin m → Matrix (Fin n) (Fin n) ℂ), 0 < n ∧
      (∀ i, IsSelfAdjoint (X i)) ∧ (∀ i, ‖X i‖ ≤ ‖x i‖) ∧
      ∀ w : List (Fin m), w.length ≤ k →
        ‖(n : ℂ)⁻¹ * (w.map X).prod.trace - τ (w.map x).prod‖ < ε

end Ultrapower

section VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Faithful normal tracial state.** Let `M` be a von Neumann algebra on a complex Hilbert space
`H`. A linear functional `τ : M → ℂ` is a faithful normal tracial state if it is a tracial state,
`τ(x* x) = 0` implies `x = 0`, and `τ` preserves suprema of increasing families of positive
elements: if a nonempty set `S` of positive elements of `M`, directed for the order `x ≤ y` meaning
that `y - x` is a positive operator, has least upper bound `a` in `M`, then `τ(a)` is the least
upper bound of the values of `τ` on `S`. -/
structure IsFaithfulNormalTracialState (M : VonNeumannAlgebra H) (τ : M →ₗ[ℂ] ℂ) : Prop
    extends IsTracialState τ where
  /-- `τ` is faithful. -/
  faithful (x : M) : τ (star x * x) = 0 → x = 0
  /-- `τ` is normal. -/
  normal (S : Set M) (a : M) : S.Nonempty → DirectedOn (· ≤ ·) S → (∀ x ∈ S, 0 ≤ x) →
    IsLUB S a → IsLUB ((fun x => (τ x).re) '' S) (τ a).re

/-- **Hyperfinite II₁ factor.** Let `M` be a von Neumann algebra on a complex Hilbert space `H` and
`τ : M → ℂ` a linear functional. Then `M` with the trace `τ` is a hyperfinite `II₁` factor if `τ` is
a faithful normal tracial state, the center of `M` consists of the scalar multiples of the identity,
`M` is infinite-dimensional, and there is an increasing sequence of finite-dimensional star
subalgebras of the bounded operators on `H` such that `M` is the least von Neumann algebra that
contains all of them. -/
structure IsHyperfiniteIIOneFactor (M : VonNeumannAlgebra H) (τ : M →ₗ[ℂ] ℂ) : Prop
    extends IsFaithfulNormalTracialState M τ where
  /-- The center of `M` is trivial. -/
  eq_smul_one_of_mem_center (x : H →L[ℂ] H) : x ∈ M → x ∈ M.commutant → ∃ c : ℂ, x = c • 1
  /-- `M` is infinite-dimensional. -/
  not_finiteDimensional : ¬ FiniteDimensional ℂ M
  /-- `M` is the least von Neumann algebra containing the terms of an increasing sequence of
  finite-dimensional star subalgebras. -/
  exists_generatedBy : ∃ F : ℕ → StarSubalgebra ℂ (H →L[ℂ] H), Monotone F ∧
    (∀ k, FiniteDimensional ℂ (F k)) ∧
      VonNeumannAlgebra.generatedBy (⋃ k, (F k : Set (H →L[ℂ] H))) = M

/-- **The Connes embedding conjecture.** Let `R` be a hyperfinite `II₁` factor on a separable
complex Hilbert space, with trace `ρ`, and let `ω` be a free ultrafilter on
`ℕ`, one that contains the complement of every finite set. Then every von Neumann algebra `M` on a
separable complex Hilbert space, with a faithful normal tracial state `τ`, has a trace-preserving
embedding into the ultrapower `(R^ω, ρ_ω)`. The statement is made for every such `R`, `ρ` and `ω`,
and the Hilbert spaces are taken in the universe `Type`.

Ji, Natarajan, Vidick, Wright and Yuen report a refutation of the conjecture (*MIP\* = RE*,
arXiv:2001.04383v4, abstract).

Source: A. Connes, *Classification of injective factors. Cases II₁, II_∞, III_λ, λ ≠ 1*,
Ann. of Math. 104 (1976), 73–115 (not read; unverified); N. Ozawa, *About the Connes embedding
conjecture: algebraic approaches*, Jpn. J. Math. 8 (2013), 147–183,
<https://doi.org/10.1007/s11537-013-1280-5> (not read; unverified). -/
def ConnesEmbeddingConjecture : Prop :=
  ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K] (R : VonNeumannAlgebra K) (ρ : R →ₗ[ℂ] ℂ)
    (hρ : IsHyperfiniteIIOneFactor R ρ) (ω : Ultrafilter ℕ), (ω : Filter ℕ) ≤ cofinite →
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [TopologicalSpace.SeparableSpace H] (M : VonNeumannAlgebra H) (τ : M →ₗ[ℂ] ℂ),
        IsFaithfulNormalTracialState M τ →
          EmbedsInUltrapower τ hρ.toIsFaithfulNormalTracialState.toIsTracialState ω

end VonNeumannAlgebra

end MathlibExt.Analysis.VonNeumannAlgebra

end
