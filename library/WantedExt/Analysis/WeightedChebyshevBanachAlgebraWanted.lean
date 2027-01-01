/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Weighted Chebyshev sequence spaces

The weighted Chebyshev space stores the weighted coordinates of vector-valued Chebyshev
coefficients in Mathlib's complete `ℓ¹` space. For `ν > 1` the actual coefficient at index `k` is
recovered by dividing by the weight `1` at `k = 0` and `2 * ν ^ k` at positive indices. For `n > 0`
the norm is the maximum of the coordinatewise weighted `ℓ¹` norms; for `n = 0` it is the empty
supremum, zero.

Discrete Chebyshev convolution is the bilateral convolution of the even extensions of the
coefficient sequences. Its Banach-algebra properties are stated separately.

## References

* J. Cyranka and J.-P. Lessard, *Validated forward integration scheme for parabolic PDEs via
  Chebyshev series*, arXiv:2101.00684, §2.1, (19)–(22) and (24),
  <https://arxiv.org/abs/2101.00684>. Their space `X_{ν,1}` of sequences `a_{k,j}`, restricted to
  the sequences with `a_{k,j} = 0` for `j > 0`, is the weighted space here for `n = 1`, with norm
  `|a₀| + 2 ∑_{k ≥ 1} |a_k| ν ^ k`; their discrete convolution of even extensions (22) and the
  Banach-algebra inequality `‖a * b‖ ≤ ‖a‖ ‖b‖` (21), for `ν ≥ 1`, restrict to it.
* J.-P. Lessard and C. Reinhardt, *Rigorous numerics for nonlinear differential equations using
  Chebyshev series*, SIAM J. Numer. Anal. 52 (2014), 1–22, (2) and §2,
  <https://doi.org/10.1137/13090883X>: the expansion `u = a₀ + 2 ∑_{k ≥ 1} a_k T_k` and the
  product of two such expansions as the convolution `∑_{k₁ + k₂ = k, kᵢ ∈ ℤ} a_{|k₁|} b_{|k₂|}`.
* J. B. van den Berg and R. Sheombarsing, *Rigorous numerics for ODEs using Chebyshev series and
  domain decomposition*, J. Comput. Dyn. 8(3) (2021), 353–401, Sections 2.1–2.2, Propositions 1–3
  and Lemma 1, <https://doi.org/10.3934/jcd.2021015> (not read; unverified). The source was read in
  the authors' 2020 copy; its section and proposition numbering agrees with the journal citation.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace MathlibExt.Analysis.WeightedChebyshevBanachAlgebraWanted

/-- The Chebyshev coefficient weight: `1` at index zero and `2 * ν ^ k` at every positive index. -/
def chebyshevWeight (ν : ℝ) (k : ℕ) : ℝ := if k = 0 then 1 else 2 * ν ^ k

/-- For `ν > 1`, every Chebyshev coefficient weight is positive. -/
theorem chebyshevWeight_pos {ν : ℝ} (hν : 1 < ν) (k : ℕ) : 0 < chebyshevWeight ν k := by
  rw [chebyshevWeight]
  split
  · positivity
  · exact mul_pos (by norm_num) (pow_pos (lt_trans zero_lt_one hν) _)

/-- **Weighted Chebyshev sequence space.** For `ν > 1`, an element of `WeightedChebyshevSpace ν n`
stores, for all `j : Fin n`, the `ℓ¹` sequence whose `k`-th term is

`(if k = 0 then 1 else 2 * ν ^ k) * a k j`.

Thus, for `ν > 1` and `n > 0`, its inherited norm is

`max_j (|a 0 j| + 2 * ∑' k : ℕ, |a (k + 1) j| * ν ^ (k + 1))`.

The parameter is written `_ν` because the carrier is represented by weighted coordinates; `ν`
controls their interpretation through `coeff`. The carrier is a finite product of complete `ℓ¹`
spaces and therefore inherits a complete normed real vector-space structure.

Source: van den Berg and Sheombarsing (2021), Section 2.2.

Source: Cyranka and Lessard, arXiv:2101.00684, §2.1, (19)–(20), on the sequences with second
index zero, for one coordinate. -/
@[reducible]
def WeightedChebyshevSpace (_ν : ℝ) (n : ℕ) := Fin n → lp (fun _ : ℕ => ℝ) 1

/-- For `ν > 1`, the actual Chebyshev coefficient represented by an element of the weighted space.
At `ν = 0` the division would lose the coordinates stored at positive indices. -/
def coeff {ν : ℝ} {n : ℕ} (a : WeightedChebyshevSpace ν n) (k : ℕ) (j : Fin n) : ℝ :=
  a j k / chebyshevWeight ν k

/-- Construct a weighted Chebyshev sequence from coefficients whose weighted coordinate sequences
belong to `ℓ¹`. -/
def ofCoefficients (ν : ℝ) (n : ℕ) (a : ℕ → Fin n → ℝ)
    (ha : ∀ j, Memℓp (fun k => chebyshevWeight ν k * a k j) 1) :
    WeightedChebyshevSpace ν n :=
  fun j => ⟨fun k => chebyshevWeight ν k * a k j, ha j⟩

@[simp]
theorem coeff_ofCoefficients {ν : ℝ} (hν : 1 < ν) {n : ℕ} (a : ℕ → Fin n → ℝ)
    (ha : ∀ j, Memℓp (fun k => chebyshevWeight ν k * a k j) 1) (k : ℕ) (j : Fin n) :
    coeff (ofCoefficients ν n a ha) k j = a k j := by
  rw [coeff, ofCoefficients]
  exact mul_div_cancel_left₀ _ (chebyshevWeight_pos hν k).ne'

/-- For `ν > 1`, the coordinatewise norm in the source's coefficient notation. -/
def coordinateNorm {ν : ℝ} {n : ℕ} (a : WeightedChebyshevSpace ν n) (j : Fin n) : ℝ :=
  |coeff a 0 j| + 2 * ∑' k : ℕ, |coeff a (k + 1) j| * ν ^ (k + 1)

/-- For `ν > 1`, the norm of one coordinate is exactly
`|coeff a 0 j| + 2 * ∑' k : ℕ, |coeff a (k + 1) j| * ν ^ (k + 1)`.

Source: van den Berg and Sheombarsing (2021), Section 2.2.

Source: Cyranka and Lessard, arXiv:2101.00684, §2.1, (19)–(20), on the sequences with second
index zero. -/
theorem norm_apply_eq_coordinateNorm {ν : ℝ} (hν : 1 < ν) {n : ℕ}
    (a : WeightedChebyshevSpace ν n) (j : Fin n) : ‖a j‖ = coordinateNorm a j := by
  rw [lp.norm_eq_tsum_rpow (by norm_num)]
  norm_num
  rw [coordinateNorm]
  have hs : Summable fun i : ℕ => |a j i| := by
    simpa [Real.norm_eq_abs] using (lp.memℓp (a j)).summable (by norm_num)
  rw [← hs.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  congr 1
  · simp [coeff, chebyshevWeight]
  · rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    rw [coeff, chebyshevWeight, ite_eq_right (by omega), abs_div]
    have hpow : 0 < ν ^ (k + 1) := pow_pos (lt_trans zero_lt_one hν) _
    have hden : 0 < 2 * ν ^ (k + 1) := mul_pos (by norm_num) hpow
    rw [abs_of_pos hden]
    field_simp

/-- The inherited norm is the supremum of the coordinatewise `ℓ¹` norms: their maximum for `n > 0`,
and zero for `n = 0`. For `ν > 1` these are the source's coordinatewise weighted norms. -/
theorem norm_eq_weightedChebyshevNorm {ν : ℝ} {n : ℕ}
    (a : WeightedChebyshevSpace ν n) : ‖a‖ = ((Finset.univ.sup fun j => ‖a j‖₊ : NNReal) : ℝ) :=
  Pi.norm_def a

/-- The coefficient of the discrete Chebyshev convolution. This is the sum over all integer pairs
`k₁ + k₂ = k` of `a |k₁| j * b |k₂| j`, written as a single sum over `k₁`.

Source: van den Berg and Sheombarsing (2021), Section 2.1, Proposition 2.

Source: Lessard and Reinhardt (2014), §2, the convolution formula after Lemma 2.1; Cyranka and
Lessard, arXiv:2101.00684, §2.1, (22). -/
def chebyshevConvolutionCoeff {ν : ℝ} {n : ℕ} (a b : WeightedChebyshevSpace ν n)
    (k : ℕ) (j : Fin n) : ℝ :=
  ∑' k₁ : ℤ, coeff a k₁.natAbs j * coeff b ((k : ℤ) - k₁).natAbs j

/-- A multiplication gives the source's componentwise Chebyshev Banach algebra when its coefficients
are the discrete Chebyshev convolution, it is an associative real-algebra multiplication, and it
satisfies the submultiplicative norm bound. Completeness and the additive normed-space structure
come from `WeightedChebyshevSpace`'s `ℓ¹` representation. -/
structure IsChebyshevBanachAlgebra {ν : ℝ} {n : ℕ}
    (mul : WeightedChebyshevSpace ν n → WeightedChebyshevSpace ν n →
      WeightedChebyshevSpace ν n) : Prop where
  /-- The bilateral series defining every convolution coefficient is summable. -/
  convolution_summable : ∀ (a b : WeightedChebyshevSpace ν n) (k : ℕ) (j : Fin n),
    Summable fun k₁ : ℤ => coeff a k₁.natAbs j * coeff b ((k : ℤ) - k₁).natAbs j
  /-- Multiplication has the discrete Chebyshev convolution coefficients. -/
  coeff_mul : ∀ a b k j, coeff (mul a b) k j = chebyshevConvolutionCoeff a b k j
  /-- The weighted norm is submultiplicative. -/
  norm_mul_le : ∀ a b, ‖mul a b‖ ≤ ‖a‖ * ‖b‖
  /-- Chebyshev convolution is associative. -/
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  /-- Chebyshev convolution distributes over addition on the left. -/
  add_mul : ∀ a b c, mul (a + b) c = mul a c + mul b c
  /-- Chebyshev convolution distributes over addition on the right. -/
  mul_add : ∀ a b c, mul a (b + c) = mul a b + mul a c
  /-- Real scalar multiplication is compatible with Chebyshev convolution. -/
  smul_mul : ∀ r : ℝ, ∀ a b, mul (r • a) b = r • mul a b

/-- **Weighted Chebyshev Banach algebra.** For `ν > 1` and `n ≥ 1`, componentwise discrete
Chebyshev convolution defines a real Banach-algebra multiplication on `WeightedChebyshevSpace ν n`,
and its norm is submultiplicative. The hypotheses `_hν` and `_hn` record the source's parameter
range; their proof terms do not enter the algebra-structure predicate.

Source: van den Berg and Sheombarsing (2021), Section 2.2, Proposition 3.

Source: Cyranka and Lessard, arXiv:2101.00684, §2.1, (21), on the sequences with second index
zero; with the maximum over coordinates the bound holds coordinatewise. -/
public theorem_wanted exists_chebyshevBanachAlgebra {ν : ℝ} (_hν : 1 < ν) {n : ℕ}
    (_hn : 0 < n) :
    ∃ mul, IsChebyshevBanachAlgebra
      (ν := ν) (n := n) mul

end MathlibExt.Analysis.WeightedChebyshevBanachAlgebraWanted
