/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.CalzadoSieveEulerProduct
public import MathlibExt.NumberTheory.PrimeCounting.CalzadoTotientsFifthToHalf
public import MathlibExt.NumberTheory.PrimeCounting.CalzadoTotientsNearSqrt
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Algebra.Order.Antidiag.Nat
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.NumberTheory.ZetaValues
import MathlibExt.NumberTheory.ArithmeticFunction.GronwallSigmaLimsup
import MathlibExt.NumberTheory.PrimeCounting.MertensSecondTheorem
import MathlibExt.NumberTheory.PrimeCounting.Uniform.PrimeMean
import MathlibExt.NumberTheory.PrimeCounting.WeakPNTArithmeticProgression
import MathlibExt.NumberTheory.PrimeCounting.WeightedLargeSieve

/-!
# Order of magnitude of the sifted shifted primes

Let `a` be a nonzero even integer and let `S(x)` be the number of primes `n ≤ x` such that no
prime `q < x^{1/5}` divides `n + a`. This file proves
`MetaMathlibExt.calzado_shifted_primes_sifted_asymp`: for all large `x`, `S(x)` lies between two
constant multiples of `x / (log x)^2`.

The weighted prime counts (`thw` and `Tw`) carry the weight `log p * (1 - p / x)`. The proof
has two halves.

* A Bombieri–Vinogradov theorem for the single residue class `-a` and a single cutoff `x`: the
  weighted sums over the primes `p ≡ -a mod m` differ from `x / (2 φ(m))` by at most
  `x / (log x)^A` on average over the moduli `m ≤ √x / (log x)^B` coprime to `a`. The characters
  are reduced to primitive ones. Conductors up to a power of `log x` are handled by the
  Siegel–Walfisz theorem `ArithmeticFunction.vonMangoldt.exists_firstMean_error`, larger ones by
  Vaughan's identity, the Pólya–Vinogradov inequality for the type I sums and the multiplicative
  large sieve for the type II sums. The multiplicative large sieve comes from Gauss sums of
  primitive characters and `MathlibExt.NumberTheory.PrimeCounting.largeSieve_of_hilbert`, applied
  with a cosecant Hilbert inequality at the Farey fractions. In the type II sums the weight
  `1 - n / x` is separated by the Perron formula `PerronKernel.smoothed_perron` for the first
  Riesz kernel.
* Selberg's `Λ²` upper bound sieve with these remainders bounds `S(x)` from above. For the lower
  bound, the Buchstab identity from a fixed sifting level `w` up to `z = x^{1/5}` writes the
  sifted sum as the sum at level `w`, which is `x V(w) / 2` up to a small error, where
  `V(y) = ∏_{p < y, p ∤ a} (1 - 1/(p - 1))`, minus one sum for each sifting prime `q ∈ [w, z)`,
  bounded by Selberg's sieve. These bounds are compared with `V(z)` through Mertens' theorems,
  lower bounds for the Selberg denominator (asymptotics below the level `q`, one step of
  inclusion–exclusion up to `q^e`, and Rankin's trick beyond), and an explicit numerical estimate
  over blocks of sifting primes: after splitting off the telescoping main term `V(w) - V(z)`,
  the excess sum with summands `(1 / G - V(q)) / (q - 1)` is at most `9/10` of `V(z)`.

## Main results

* `MetaMathlibExt.calzado_shifted_primes_sifted_asymp`: the bounds
  `C₁ x / (log x)^2 < S(x) < C₂ x / (log x)^2` for all large `x`.

## References

* Angel Calzado, *A Bombieri-Vinogradov Result to Address the Parity Problem*, INTEGERS 26
  (2026), Article A117, Lemma 6.
-/

open Filter Topology

namespace MetaMathlibExt

noncomputable section

open Real Finset

namespace SiftedShiftedPrimes

section Definitions

open Real Finset Filter


/-- Weighted prime sum in a class: `∑_{p ≤ x, m ∣ p - b} log p * (1 - p / x)`. -/
private def thw (x : ℝ) (m : ℕ) (b : ℤ) : ℝ :=
  ∑ p ∈ (range (⌊x⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ (m : ℤ) ∣ (p : ℤ) - b),
    Real.log p * (1 - p / x)

/-- Weighted Chebyshev sum twisted by a Dirichlet character. -/
private def psiw (x : ℝ) {N : ℕ} (χ : DirichletCharacter ℂ N) : ℂ :=
  ∑ n ∈ range (⌊x⌋₊ + 1),
    (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * ((1 - (n : ℝ) / x : ℝ) : ℂ)

/-- Primes `p < y` not dividing `a`. -/
private def sievePrimes (a : ℤ) (y : ℝ) : Finset ℕ :=
  (range ⌈y⌉₊).filter (fun p : ℕ => p.Prime ∧ ¬ (p : ℤ) ∣ a ∧ (p : ℝ) < y)

/-- Product of the sieving primes below `y`. -/
private def Pz (a : ℤ) (y : ℝ) : ℕ := ∏ p ∈ sievePrimes a y, p

/-- `V(y) = ∏ (1 - 1/(p-1))` over the sieving primes below `y`. -/
private def Vf (a : ℤ) (y : ℝ) : ℝ := ∏ p ∈ sievePrimes a y, (1 - 1 / ((p : ℝ) - 1))

/-- `h(d) = ∏_{p ∣ d} 1/(p-2)`. -/
private def hf (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, 1 / ((p : ℝ) - 2)

/-- Selberg denominator `G(y, ξ) = ∑_{d ∣ P(y), d < ξ} h(d)`. -/
private def Gf (a : ℤ) (y ξ : ℝ) : ℝ := ∑ d ∈ (Pz a y).divisors.filter (fun d : ℕ => (d : ℝ) < ξ),
    hf d

/-- `H(ξ) = ∑ h(d)` over squarefree `d < ξ` coprime to `a`. -/
private def Hf (a : ℤ) (ξ : ℝ) : ℝ :=
  ∑ d ∈ (range ⌈ξ⌉₊).filter (fun d : ℕ => (d : ℝ) < ξ ∧ Squarefree d ∧ Nat.Coprime d a.natAbs), hf d

/-- Local factor of the singular constant. -/
private def fa (a : ℤ) (p : ℕ) : ℝ :=
  if (p : ℤ) ∣ a then 1 - 1 / (p : ℝ) else ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))

/-- Partial products of the singular constant over primes `p < y`. -/
private def caPartial (a : ℤ) (y : ℝ) : ℝ :=
  ∏ p ∈ (range ⌈y⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < y), fa a p

/-- The singular constant. -/
private def ca (a : ℤ) : ℝ := limUnder atTop (caPartial a)

/-- Weighted sifted sum: primes `p ≤ x` with `m₀ ∣ p + a` and `p + a` free of sieving primes
below `y`, weighted by `log p * (1 - p / x)`. -/
private def Tw (a : ℤ) (x : ℝ) (m₀ : ℕ) (y : ℝ) : ℝ :=
  ∑ p ∈ (range (⌊x⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ (m₀ : ℤ) ∣ (p : ℤ) + a ∧
      ∀ q ∈ sievePrimes a y, ¬ (q : ℤ) ∣ (p : ℤ) + a),
    Real.log p * (1 - p / x)

/-- Remainder in the progression `-a mod m`. -/
private def rem (a : ℤ) (x : ℝ) (m : ℕ) : ℝ := thw x m (-a) - x / (2 * (m.totient : ℝ))

open Classical in
/-- Primitive Dirichlet characters modulo `m`. -/
private def primChars (m : ℕ) : Finset (DirichletCharacter ℂ m) :=
  (Finset.univ : Finset (DirichletCharacter ℂ m)).filter (fun χ : DirichletCharacter ℂ m =>
      χ.IsPrimitive)

end Definitions

section MultiplicativeLargeSieve

open Real Finset Filter


section

open ComplexConjugate

/-! ### Cosecant sums over separated points -/

private theorem mls_inv_sin_sq_le {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ π / 2) :
    (1 / Real.sin θ) ^ 2 ≤ 1 / θ ^ 2 + 1 := by
  have hs : Real.sin (Real.arctan θ) ≤ Real.sin θ := by
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · have := Real.arctan_nonneg.mpr h0.le
      linarith [Real.pi_pos]
    · exact h1
    · exact Real.arctan_le_self h0.le
  rw [Real.sin_arctan] at hs
  have hq : 0 < √(1 + θ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hpos : 0 < θ / √(1 + θ ^ 2) := div_pos h0 hq
  have hsin : 0 < Real.sin θ := lt_of_lt_of_le hpos hs
  have hsq : θ ^ 2 / (1 + θ ^ 2) ≤ Real.sin θ ^ 2 := by
    have := pow_le_pow_left₀ hpos.le hs 2
    rwa [div_pow, Real.sq_sqrt (by positivity)] at this
  rw [div_pow, one_pow, div_le_iff₀ (by positivity)]
  have h2 : (1 / θ ^ 2 + 1) * (θ ^ 2 / (1 + θ ^ 2)) = 1 := by
    field_simp
  calc (1 : ℝ) = (1 / θ ^ 2 + 1) * (θ ^ 2 / (1 + θ ^ 2)) := h2.symm
    _ ≤ (1 / θ ^ 2 + 1) * Real.sin θ ^ 2 := by gcongr

private theorem mls_side {ι : Type*} (A : Finset ι) (u : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hlo : ∀ t ∈ A, δ ≤ u t) (hhi : ∀ t ∈ A, u t ≤ 1 / 2)
    (hsep : ∀ t ∈ A, ∀ t' ∈ A, t ≠ t' → δ ≤ |u t - u t'|) :
    ∑ t ∈ A, 1 / u t ^ 2 ≤ π ^ 2 / 6 / δ ^ 2 ∧ (A.card : ℝ) ≤ 1 / (2 * δ) := by
  classical
  set φ : ι → ℕ := fun t => ⌊u t / δ⌋₊ with hφ
  have hφ1 : ∀ t ∈ A, 1 ≤ φ t := fun t ht =>
    Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hδ, one_mul]; exact hlo t ht)
  have hφle : ∀ t ∈ A, δ * φ t ≤ u t := fun t ht => by
    have := Nat.floor_le (div_nonneg (hδ.le.trans (hlo t ht)) hδ.le)
    rw [le_div_iff₀ hδ] at this
    simp only [hφ]
    linarith
  have hφlt : ∀ t ∈ A, u t < δ * (φ t + 1) := fun t ht => by
    have := Nat.lt_floor_add_one (u t / δ)
    rw [div_lt_iff₀ hδ] at this
    simp only [hφ]
    linarith
  have hinj : Set.InjOn φ A := by
    intro t ht t' ht' h
    by_contra hne
    have hs := hsep t ht t' ht' hne
    have h1 := hφle t ht
    have h2 := hφle t' ht'
    have h3 := hφlt t ht
    have h4 := hφlt t' ht'
    rw [h] at h1 h3
    have : |u t - u t'| < δ := by
      rw [abs_lt]
      constructor <;> nlinarith
    linarith
  constructor
  · calc ∑ t ∈ A, 1 / u t ^ 2 ≤ ∑ t ∈ A, 1 / (δ * φ t) ^ 2 := by
          apply Finset.sum_le_sum
          intro t ht
          have hpos : 0 < δ * φ t := mul_pos hδ (by exact_mod_cast hφ1 t ht)
          gcongr
          exact hφle t ht
      _ = ∑ k ∈ A.image φ, 1 / (δ * k) ^ 2 :=
          (Finset.sum_image (f := fun k : ℕ => 1 / (δ * (k : ℝ)) ^ 2) hinj).symm
      _ = (∑ k ∈ A.image φ, 1 / (k : ℝ) ^ 2) / δ ^ 2 := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro k _
          rw [mul_pow, div_div, mul_comm]
      _ ≤ π ^ 2 / 6 / δ ^ 2 := by
          gcongr
          exact sum_le_hasSum _ (fun _ _ => by positivity) hasSum_zeta_two
  · have hsub : A.image φ ⊆ Finset.Icc 1 ⌊1 / (2 * δ)⌋₊ := by
      intro k hk
      rw [Finset.mem_image] at hk
      obtain ⟨t, ht, rfl⟩ := hk
      rw [Finset.mem_Icc]
      refine ⟨hφ1 t ht, Nat.floor_le_floor ?_⟩
      rw [div_le_div_iff₀ hδ (by positivity)]
      nlinarith [hhi t ht]
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc, Nat.add_sub_cancel] at hc
    calc (A.card : ℝ) ≤ ⌊1 / (2 * δ)⌋₊ := by exact_mod_cast hc
      _ ≤ 1 / (2 * δ) := Nat.floor_le (by positivity)

/-- The circle distance is at most the absolute value of any integer shift. -/
private theorem mls_circ_le (y : ℝ) (k : ℤ) : ‖((y : ℝ) : AddCircle (1 : ℝ))‖ ≤ |y - k| := by
  have h1 : ‖((y : ℝ) : AddCircle (1 : ℝ))‖ = ‖((y - k : ℝ) : AddCircle (1 : ℝ))‖ := by
    rw [UnitAddCircle.norm_eq, UnitAddCircle.norm_eq, round_sub_intCast]
    congr 1
    push_cast
    ring
  rw [h1]
  exact (QuotientAddGroup.norm_mk_le_norm).trans_eq (Real.norm_eq_abs _)

private theorem mls_csc_sum {ι : Type*} [Fintype ι] (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s → δ ≤ ‖((x r - x s : ℝ) : AddCircle (1 : ℝ))‖) (s : ι) :
    ∑ t, (1 / Real.sin (π * (x t - x s))) ^ 2 ≤ 1 / (3 * δ ^ 2) + 1 / δ := by
  classical
  set v : ι → ℝ := fun t => (x t - x s) - round (x t - x s) with hv
  have hvsep : ∀ t t', t ≠ t' → δ ≤ |v t - v t'| := by
    intro t t' htt
    refine (hsep t t' htt).trans ?_
    have := mls_circ_le (x t - x t') (round (x t - x s) - round (x t' - x s))
    convert this using 2
    simp only [hv]
    push_cast
    ring
  have hvnorm : ∀ t, |v t| = ‖((x t - x s : ℝ) : AddCircle (1 : ℝ))‖ := by
    intro t
    rw [UnitAddCircle.norm_eq]
  have hvlo : ∀ t, t ≠ s → δ ≤ |v t| := fun t ht => (hvnorm t).symm ▸ hsep t s ht
  have hvhi : ∀ t, |v t| ≤ 1 / 2 := fun t => by
    rw [hvnorm t]
    have := AddCircle.norm_le_half_period (1 : ℝ) (x := ((x t - x s : ℝ) : AddCircle (1 : ℝ)))
      one_ne_zero
    simpa using this
  -- the termwise bound
  have hterm : ∀ t, t ≠ s →
      (1 / Real.sin (π * (x t - x s))) ^ 2 ≤ 1 / π ^ 2 * (1 / |v t| ^ 2) + 1 := by
    intro t ht
    have hsq : Real.sin (π * (x t - x s)) ^ 2 = Real.sin (π * |v t|) ^ 2 := by
      have e1 : π * (x t - x s) = π * v t + (round (x t - x s) : ℤ) * π := by
        simp only [hv]
        ring
      rw [e1, Real.sin_add_int_mul_pi, ← sq_abs, abs_mul, abs_neg_one_zpow, one_mul, sq_abs]
      rcases abs_choice (v t) with h | h <;> rw [h]
      rw [mul_neg, Real.sin_neg, neg_sq]
    have hpos : 0 < π * |v t| := mul_pos Real.pi_pos (hδ.trans_le (hvlo t ht))
    have hle : π * |v t| ≤ π / 2 := by
      have := hvhi t
      nlinarith [Real.pi_pos]
    have := mls_inv_sin_sq_le hpos hle
    rw [div_pow, one_pow] at this ⊢
    rw [hsq]
    calc 1 / Real.sin (π * |v t|) ^ 2 ≤ 1 / (π * |v t|) ^ 2 + 1 := this
      _ = 1 / π ^ 2 * (1 / |v t| ^ 2) + 1 := by rw [mul_pow, one_div_mul_one_div]
  have hs0 : (1 / Real.sin (π * (x s - x s))) ^ 2 = 0 := by simp
  set E := (Finset.univ : Finset ι).erase s with hE
  have hsplit : ∑ t, (1 / Real.sin (π * (x t - x s))) ^ 2 =
      ∑ t ∈ E, (1 / Real.sin (π * (x t - x s))) ^ 2 := by
    rw [hE]
    exact (Finset.sum_erase _ (f := fun t => (1 / Real.sin (π * (x t - x s))) ^ 2) hs0).symm
  have hmem : ∀ t ∈ E, t ≠ s := fun t ht => Finset.ne_of_mem_erase ht
  set P := E.filter (fun t => 0 < v t) with hP
  set M := E.filter (fun t => ¬ 0 < v t) with hM
  have hPb := mls_side P (fun t => |v t|) hδ
    (fun t ht => hvlo t (hmem t (Finset.mem_of_mem_filter t ht)))
    (fun t _ => hvhi t)
    (fun t ht t' ht' htt => by
      have h1 := (Finset.mem_filter.mp ht).2
      have h2 := (Finset.mem_filter.mp ht').2
      rw [abs_of_pos h1, abs_of_pos h2]
      exact hvsep t t' htt)
  have hMb := mls_side M (fun t => |v t|) hδ
    (fun t ht => hvlo t (hmem t (Finset.mem_of_mem_filter t ht)))
    (fun t _ => hvhi t)
    (fun t ht t' ht' htt => by
      have h1 := not_lt.mp (Finset.mem_filter.mp ht).2
      have h2 := not_lt.mp (Finset.mem_filter.mp ht').2
      rw [abs_of_nonpos h1, abs_of_nonpos h2, neg_sub_neg, abs_sub_comm]
      exact hvsep t t' htt)
  have hsumE : ∑ t ∈ E, 1 / |v t| ^ 2 ≤ 2 * (π ^ 2 / 6 / δ ^ 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not E (fun t => 0 < v t)]
    linarith [hPb.1, hMb.1]
  have hcardE : (E.card : ℝ) ≤ 1 / δ := by
    rw [← Finset.card_filter_add_card_filter_not (s := E) (fun t => 0 < v t)]
    push_cast
    have : 1 / (2 * δ) + 1 / (2 * δ) = 1 / δ := by field_simp; ring
    linarith [hPb.2, hMb.2]
  rw [hsplit]
  calc ∑ t ∈ E, (1 / Real.sin (π * (x t - x s))) ^ 2
      ≤ ∑ t ∈ E, (1 / π ^ 2 * (1 / |v t| ^ 2) + 1) :=
        Finset.sum_le_sum fun t ht => hterm t (hmem t ht)
    _ = 1 / π ^ 2 * ∑ t ∈ E, 1 / |v t| ^ 2 + E.card := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        simp
    _ ≤ 1 / π ^ 2 * (2 * (π ^ 2 / 6 / δ ^ 2)) + 1 / δ := by
        gcongr
    _ = 1 / (3 * δ ^ 2) + 1 / δ := by
        field_simp
        ring

/-! ### The cosecant Hilbert inequality -/

/-- The cosecant kernel `1 / sin (π (x r - x s))`. -/
private def mls_k {ι : Type*} (x : ι → ℝ) (r s : ι) : ℝ := 1 / Real.sin (π * (x r - x s))

/-- The cotangent kernel `cos / sin (π (x r - x s))`. -/
private def mls_c {ι : Type*} (x : ι → ℝ) (r s : ι) : ℝ :=
  Real.cos (π * (x r - x s)) / Real.sin (π * (x r - x s))

private theorem mls_k_anti {ι : Type*} (x : ι → ℝ) (r s : ι) : mls_k x s r = -mls_k x r s := by
  unfold mls_k
  rw [show π * (x s - x r) = -(π * (x r - x s)) by ring, Real.sin_neg, div_neg]

private theorem mls_c_anti {ι : Type*} (x : ι → ℝ) (r s : ι) : mls_c x s r = -mls_c x r s := by
  unfold mls_c
  rw [show π * (x s - x r) = -(π * (x r - x s)) by ring, Real.sin_neg, Real.cos_neg, div_neg]

private theorem mls_k_self {ι : Type*} (x : ι → ℝ) (r : ι) : mls_k x r r = 0 := by simp [mls_k]

private theorem mls_c_self {ι : Type*} (x : ι → ℝ) (r : ι) : mls_c x r r = 0 := by simp [mls_c]

private theorem mls_trig {ι : Type*} (x : ι → ℝ)
    (hsin : ∀ r s, r ≠ s → Real.sin (π * (x r - x s)) ≠ 0) {r s t : ι}
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    mls_k x r s * mls_k x r t = mls_k x t s * (mls_c x r t - mls_c x r s) := by
  unfold mls_k mls_c
  have h1 := hsin r s hrs
  have h2 := hsin r t hrt
  have h3 := hsin t s (Ne.symm hst)
  have e : π * (x t - x s) = π * (x r - x s) - π * (x r - x t) := by ring
  rw [e, Real.sin_sub] at h3
  rw [e, Real.sin_sub]
  generalize π * (x r - x s) = a at *
  generalize π * (x r - x t) = b at *
  have hD : Real.cos b / Real.sin b - Real.cos a / Real.sin a =
      (Real.sin a * Real.cos b - Real.cos a * Real.sin b) / (Real.sin a * Real.sin b) := by
    field_simp
  rw [hD]
  field_simp
  exact (div_self (fun h => h3 (by linarith))).symm

private theorem mls_sum_kk {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ)
    (hsin : ∀ r s, r ≠ s → Real.sin (π * (x r - x s)) ≠ 0) (s t : ι) :
    ∑ r, mls_k x r s * mls_k x r t =
      mls_k x t s * (∑ r, mls_c x r t - ∑ r, mls_c x r s) + 2 * (mls_k x t s * mls_c x t s) +
        (if s = t then ∑ r, mls_k x r s ^ 2 else 0) := by
  by_cases hst : s = t
  · subst hst
    simp [mls_k_self, sq]
  · simp only [hst, ↓reduceIte, add_zero]
    have hpt : ∀ r, mls_k x r s * mls_k x r t =
        mls_k x t s * (mls_c x r t - mls_c x r s)
          - (if r = s then mls_k x t s * mls_c x s t else 0)
          + (if r = t then mls_k x t s * mls_c x t s else 0) := by
      intro r
      by_cases hrs : r = s
      · subst hrs
        simp [hst, mls_k_self, mls_c_self]
      · by_cases hrt : r = t
        · subst hrt
          simp [hrs, mls_k_self, mls_c_self]
        · simp only [hrs, hrt, ↓reduceIte, sub_zero, add_zero]
          rw [mls_trig x hsin hrs hrt hst]
    rw [Finset.sum_congr rfl (fun r _ => hpt r), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [mls_c_anti x t s]
    ring

private theorem mls_X_zero {ι : Type*} [Fintype ι] (k : ι → ι → ℝ) (C : ι → ℝ)
    (hanti : ∀ r s, k s r = -k r s) (v : ι → ℂ) (ν : ℂ) (hν : conj ν = -ν)
    (hK : ∀ r, ∑ s, (k r s : ℂ) * v s = ν * v r) :
    ∑ s, ∑ t, ((k t s * (C t - C s) : ℝ) : ℂ) * (v s * conj (v t)) = 0 := by
  have hK' : ∀ s, ∑ t, (k t s : ℂ) * conj (v t) = ν * conj (v s) := by
    intro s
    have h := congrArg conj (hK s)
    simp only [map_sum, map_mul, Complex.conj_ofReal, hν] at h
    calc ∑ t, (k t s : ℂ) * conj (v t) = -∑ t, (k s t : ℂ) * conj (v t) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro t _
          rw [hanti]
          push_cast
          ring
      _ = ν * conj (v s) := by rw [h]; ring
  have e : ∀ s t, ((k t s * (C t - C s) : ℝ) : ℂ) * (v s * conj (v t)) =
      ((C t : ℂ) * conj (v t)) * ((k t s : ℂ) * v s) -
        ((C s : ℂ) * v s) * ((k t s : ℂ) * conj (v t)) := by
    intro s t
    push_cast
    ring
  simp_rw [e, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun s t => ((C t : ℂ) * conj (v t)) * ((k t s : ℂ) * v s))]
  simp_rw [← Finset.mul_sum, hK, hK']
  rw [sub_eq_zero]
  apply Finset.sum_congr rfl
  intro s _
  ring

private theorem mls_Y_bound {ι : Type*} [Fintype ι] (P : ι → ι → ℝ) (hsymm : ∀ s t, P s t = P t s)
    (v : ι → ℂ) :
    ‖∑ s, ∑ t, ((2 * P t s : ℝ) : ℂ) * (v s * conj (v t))‖ ≤
      2 * ∑ s, ‖v s‖ ^ 2 * ∑ t, |P t s| := by
  calc ‖∑ s, ∑ t, ((2 * P t s : ℝ) : ℂ) * (v s * conj (v t))‖
      ≤ ∑ s, ∑ t, 2 * |P t s| * (‖v s‖ * ‖v t‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
        rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_two]
    _ ≤ ∑ s, ∑ t, (|P t s| * ‖v s‖ ^ 2 + |P t s| * ‖v t‖ ^ 2) := by
        refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => ?_
        have h0 : 0 ≤ |P t s| := abs_nonneg _
        nlinarith [sq_nonneg (‖v s‖ - ‖v t‖), mul_nonneg h0 (sq_nonneg (‖v s‖ - ‖v t‖))]
    _ = 2 * ∑ s, ‖v s‖ ^ 2 * ∑ t, |P t s| := by
        have h1 : ∑ s, ∑ t, |P t s| * ‖v s‖ ^ 2 = ∑ s, ‖v s‖ ^ 2 * ∑ t, |P t s| := by
          apply Finset.sum_congr rfl
          intro s _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t _
          ring
        have h2 : ∑ t, ∑ s, |P t s| * ‖v t‖ ^ 2 = ∑ s, ‖v s‖ ^ 2 * ∑ t, |P t s| := by
          apply Finset.sum_congr rfl
          intro s _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t _
          rw [hsymm]
          ring
        simp_rw [Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun s t => |P t s| * ‖v t‖ ^ 2), h1, h2, two_mul]

private theorem mls_kc_le {ι : Type*} (x : ι → ℝ) (t s : ι) :
    |mls_k x t s * mls_c x t s| ≤ mls_k x t s ^ 2 := by
  have hc : |mls_c x t s| ≤ |mls_k x t s| := by
    unfold mls_c mls_k
    rw [abs_div, abs_div, abs_one]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
  rw [abs_mul, ← sq_abs (mls_k x t s), sq]
  exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)

private theorem mls_eig {ι : Type*} [Fintype ι] (x : ι → ℝ)
    (hsin : ∀ r s, r ≠ s → Real.sin (π * (x r - x s)) ≠ 0) {B : ℝ}
    (hsum : ∀ s, ∑ t, 3 * mls_k x t s ^ 2 ≤ B ^ 2)
    (v : ι → ℂ) (μ : ℝ) (hv : ∀ r, ∑ s, Complex.I * (mls_k x r s : ℂ) * v s = μ * v r) :
    μ ^ 2 * ∑ r, ‖v r‖ ^ 2 ≤ B ^ 2 * ∑ r, ‖v r‖ ^ 2 := by
  classical
  set k := mls_k x with hk
  set c := mls_c x with hc
  set ν : ℂ := -Complex.I * μ with hν
  have hνc : conj ν = -ν := by
    simp only [hν, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hK : ∀ r, ∑ s, (k r s : ℂ) * v s = ν * v r := by
    intro r
    have e : ∑ s, (k r s : ℂ) * v s = -Complex.I * ∑ s, Complex.I * (k r s : ℂ) * v s := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [e, hv r, hν]
    ring
  have h1 : ∑ r, ‖∑ s, (k r s : ℂ) * v s‖ ^ 2 = μ ^ 2 * ∑ r, ‖v r‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [hK, norm_mul, hν, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, one_mul, mul_pow, sq_abs]
  have h2 : ((∑ r, ‖∑ s, (k r s : ℂ) * v s‖ ^ 2 : ℝ) : ℂ) =
      ∑ s, ∑ t, ((∑ r, k r s * k r t : ℝ) : ℂ) * (v s * conj (v t)) := by
    push_cast
    simp_rw [← Complex.mul_conj', map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    ring
  set C : ι → ℝ := fun t => ∑ r, c r t with hC
  set D : ι → ℝ := fun s => ∑ r, k r s ^ 2 with hD
  have h3 : ∀ s t, ((∑ r, k r s * k r t : ℝ) : ℂ) * (v s * conj (v t)) =
      ((k t s * (C t - C s) : ℝ) : ℂ) * (v s * conj (v t)) +
        ((2 * (k t s * c t s) : ℝ) : ℂ) * (v s * conj (v t)) +
        ((if s = t then D s else 0 : ℝ) : ℂ) * (v s * conj (v t)) := by
    intro s t
    rw [hk, hc, mls_sum_kk x hsin s t]
    simp only [hC, hD]
    push_cast
    split_ifs <;> ring
  have hZ : ∑ s, ∑ t, ((if s = t then D s else 0 : ℝ) : ℂ) * (v s * conj (v t)) =
      ((∑ s, D s * ‖v s‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_eq_single s (fun t _ hts => by simp [Ne.symm hts])
      (fun h => absurd (Finset.mem_univ s) h)]
    simp only [↓reduceIte]
    rw [Complex.mul_conj']
  have hX := mls_X_zero k C (mls_k_anti x) v ν hνc hK
  have hsymm : ∀ s t, k s t * c s t = k t s * c t s := by
    intro s t
    rw [hk, hc, mls_k_anti x t s, mls_c_anti x t s]
    ring
  have hY := mls_Y_bound (fun t s => k t s * c t s) hsymm v
  set Y := ∑ s, ∑ t, ((2 * (k t s * c t s) : ℝ) : ℂ) * (v s * conj (v t)) with hYdef
  have key : ((μ ^ 2 * ∑ r, ‖v r‖ ^ 2 : ℝ) : ℂ) = Y + ((∑ s, D s * ‖v s‖ ^ 2 : ℝ) : ℂ) := by
    rw [← h1, h2]
    simp_rw [h3, Finset.sum_add_distrib]
    rw [hX, zero_add, hZ]
  have hre := congrArg Complex.re key
  simp only [Complex.ofReal_re, Complex.add_re] at hre
  have hYre : Y.re ≤ 2 * ∑ s, ‖v s‖ ^ 2 * ∑ t, |k t s * c t s| :=
    (Complex.re_le_norm Y).trans hY
  rw [hre]
  calc Y.re + ∑ s, D s * ‖v s‖ ^ 2
      ≤ 2 * ∑ s, ‖v s‖ ^ 2 * ∑ t, |k t s * c t s| + ∑ s, D s * ‖v s‖ ^ 2 := by linarith
    _ = ∑ s, ‖v s‖ ^ 2 * (∑ t, (k t s ^ 2 + 2 * |k t s * c t s|)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [hD]
        ring
    _ ≤ ∑ s, ‖v s‖ ^ 2 * B ^ 2 := by
        apply Finset.sum_le_sum
        intro s _
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        refine le_trans (Finset.sum_le_sum fun t _ => ?_) (hsum s)
        have := mls_kc_le x t s
        rw [← hk, ← hc] at this
        linarith
    _ = B ^ 2 * ∑ r, ‖v r‖ ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        ring

private theorem mls_hilbert {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ)
    (hsin : ∀ r s, r ≠ s → Real.sin (π * (x r - x s)) ≠ 0) {B : ℝ} (hB : 0 ≤ B)
    (hsum : ∀ s, ∑ t, 3 * mls_k x t s ^ 2 ≤ B ^ 2) (z : ι → ℂ) :
    ‖∑ r, ∑ s ∈ univ.erase r, z r * conj (z s) / (Real.sin (π * (x r - x s)) : ℂ)‖ ≤
      B * ∑ r, ‖z r‖ ^ 2 := by
  let H : Matrix ι ι ℂ := Matrix.of fun r s => Complex.I * (mls_k x r s : ℂ)
  have hH : H.IsHermitian := by
    ext r s
    simp only [H, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', Complex.star_def,
      Complex.conj_I, Complex.conj_ofReal]
    rw [mls_k_anti x s r]
    push_cast
    ring
  let T := Matrix.toEuclideanLin H
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have hTapp : ∀ w : EuclideanSpace ℂ ι, ∀ r, (T w).ofLp r = ∑ s, H r s * w.ofLp s := by
    intro w r
    simp only [T, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  let b := hT.eigenvectorBasis rfl
  let lam := hT.eigenvalues rfl
  have hlam : ∀ i, |lam i| ≤ B := by
    intro i
    have hb := hT.apply_eigenvectorBasis rfl i
    have hv : ∀ r, ∑ s, Complex.I * (mls_k x r s : ℂ) * (b i).ofLp s =
        (lam i : ℂ) * (b i).ofLp r := by
      intro r
      have := congrArg (fun w : EuclideanSpace ℂ ι => w.ofLp r) hb
      simp only at this
      rw [hTapp] at this
      simpa [H] using this
    have hnorm : ∑ r, ‖(b i).ofLp r‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, b.orthonormal.1 i, one_pow]
    have := mls_eig x hsin hsum (fun r => (b i).ofLp r) (lam i) hv
    rw [hnorm, mul_one, mul_one] at this
    exact abs_le_of_sq_le_sq this hB
  let w : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun r => conj (z r))
  have hform : ∑ r, ∑ s ∈ univ.erase r, z r * conj (z s) / (Real.sin (π * (x r - x s)) : ℂ) =
      -Complex.I * inner ℂ w (T w) := by
    rw [PiLp.inner_apply]
    simp only [hTapp, RCLike.inner_apply, w, H]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r)]
    simp only [Matrix.of_apply, mls_k_self, Complex.ofReal_zero, mul_zero, zero_mul, add_zero,
      RCLike.conj_conj]
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    simp only [mls_k, Complex.ofReal_div, Complex.ofReal_one]
    linear_combination (z r * conj (z s) / (Real.sin (π * (x r - x s)) : ℂ)) * Complex.I_sq
  have hexp : inner ℂ w (T w) = ∑ i, inner ℂ w (b i) * ((lam i : ℂ) * inner ℂ (b i) w) := by
    rw [← b.sum_inner_mul_inner w (T w)]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    rw [← hT (b i) w, hT.apply_eigenvectorBasis rfl i, inner_smul_left, RCLike.conj_ofReal]
    rfl
  have hw : ‖w‖ ^ 2 = ∑ r, ‖z r‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [w]
  rw [hform, norm_mul, norm_neg, Complex.norm_I, one_mul, hexp, ← hw,
    ← b.sum_sq_norm_inner_right w, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_inner_symm w (b i)]
  have := hlam i
  have h0 : 0 ≤ ‖inner ℂ (b i) w‖ := norm_nonneg _
  nlinarith [mul_nonneg h0 h0]

/-! ### Farey spacing -/

private theorem mls_norm_ge (j : ℤ) (n : ℕ) (hn : 0 < n) (hj : ¬ (n : ℤ) ∣ j) :
    1 / (n : ℝ) ≤ ‖(((j : ℝ) / n : ℝ) : AddCircle (1 : ℝ))‖ := by
  rw [UnitAddCircle.norm_eq]
  set k := round ((j : ℝ) / n) with hk
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have e : (j : ℝ) / n - k = ((j - k * n : ℤ) : ℝ) / n := by
    push_cast
    field_simp
  have hne : j - k * n ≠ 0 := by
    intro h
    apply hj
    exact ⟨k, by linarith⟩
  rw [e, abs_div, abs_of_pos hnR]
  gcongr
  exact_mod_cast Int.one_le_abs hne

private theorem mls_farey_sep {Q : ℕ} (hQ : 2 ≤ Q) {m m' b b' : ℕ} (hm : 1 ≤ m) (hmQ : m ≤ Q)
    (hm' : 1 ≤ m') (hm'Q : m' ≤ Q) (hb : b < m) (hb' : b' < m') (hcop : b.Coprime m)
    (hcop' : b'.Coprime m') (hne : ¬ (m = m' ∧ b = b')) :
    1 / ((Q : ℝ) * (Q - 1)) ≤ ‖(((b : ℝ) / m - b' / m' : ℝ) : AddCircle (1 : ℝ))‖ := by
  have hQR : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm'R : (1 : ℝ) ≤ m' := by exact_mod_cast hm'
  have hmQR : (m : ℝ) ≤ Q := by exact_mod_cast hmQ
  have hm'QR : (m' : ℝ) ≤ Q := by exact_mod_cast hm'Q
  by_cases hmm : m = m'
  · subst hmm
    have hbb : b ≠ b' := fun h => hne ⟨rfl, h⟩
    have e : (b : ℝ) / m - b' / m = (((b : ℤ) - b' : ℤ) : ℝ) / (m : ℕ) := by
      push_cast
      ring
    rw [e]
    have hnd : ¬ ((m : ℕ) : ℤ) ∣ ((b : ℤ) - b') := by
      intro h
      have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> omega)
      omega
    refine le_trans ?_ (mls_norm_ge _ m (by omega) hnd)
    rw [one_div_le_one_div (by nlinarith) (by linarith)]
    nlinarith
  · have e : (b : ℝ) / m - b' / m' = (((b : ℤ) * m' - b' * m : ℤ) : ℝ) / ((m * m' : ℕ)) := by
      push_cast
      field_simp
    rw [e]
    have hnd : ¬ ((m * m' : ℕ) : ℤ) ∣ ((b : ℤ) * m' - b' * m) := by
      intro h
      apply hmm
      have h1 : (m : ℤ) ∣ (b : ℤ) * m' - b' * m :=
        (Int.natCast_dvd_natCast.mpr (Nat.dvd_mul_right m m')).trans (by exact_mod_cast h)
      have h2 : (m' : ℤ) ∣ (b : ℤ) * m' - b' * m :=
        (Int.natCast_dvd_natCast.mpr (Nat.dvd_mul_left m' m)).trans (by exact_mod_cast h)
      have h1' : (m : ℤ) ∣ (b : ℤ) * m' := by
        have := dvd_add h1 (Dvd.intro_left (b' : ℤ) rfl : (m : ℤ) ∣ b' * m)
        simpa using this
      have h2' : (m' : ℤ) ∣ (b' : ℤ) * m := by
        have := dvd_sub (Dvd.intro_left (b : ℤ) rfl : (m' : ℤ) ∣ b * m') h2
        simpa using this
      have h1n : m ∣ b * m' := by exact_mod_cast h1'
      have h2n : m' ∣ b' * m := by exact_mod_cast h2'
      have d1 : m ∣ m' := (Nat.Coprime.symm hcop).dvd_of_dvd_mul_left h1n
      have d2 : m' ∣ m := (Nat.Coprime.symm hcop').dvd_of_dvd_mul_left h2n
      exact Nat.dvd_antisymm d1 d2
    refine le_trans ?_ (mls_norm_ge _ (m * m') (Nat.mul_pos (by omega) (by omega)) hnd)
    have hprod : ((m * m' : ℕ) : ℝ) ≤ (Q : ℝ) * (Q - 1) := by
      push_cast
      rcases lt_or_gt_of_ne hmm with h | h
      · have : (m : ℝ) + 1 ≤ m' := by exact_mod_cast h
        nlinarith
      · have : (m' : ℝ) + 1 ≤ m := by exact_mod_cast h
        nlinarith
    rw [one_div_le_one_div (by nlinarith) (by push_cast; nlinarith)]
    exact hprod

private theorem mls_sin_ne {δ y : ℝ} (hδ : 0 < δ) (h : δ ≤ ‖((y : ℝ) : AddCircle (1 : ℝ))‖) :
    Real.sin (π * y) ≠ 0 := by
  intro hs
  rw [Real.sin_eq_zero_iff] at hs
  obtain ⟨n, hn⟩ := hs
  have hy : y = n := by
    have := Real.pi_pos
    field_simp at hn
    linarith
  rw [hy, UnitAddCircle.norm_eq, round_intCast, sub_self, abs_zero] at h
  linarith

/-! ### Characters and Gauss sums -/

private theorem mls_conj_char {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) {b : ZMod m}
    (hb : IsUnit b) : conj (χ b) = χ b⁻¹ := by
  have h1 : χ b * χ b⁻¹ = 1 := by rw [← map_mul, ZMod.mul_inv_of_unit _ hb, map_one]
  rw [← Complex.star_def, MulChar.star_apply', MulChar.inv_apply_eq_inv']
  exact inv_eq_of_mul_eq_one_right h1

private theorem mls_char_orth {m : ℕ} [NeZero m] (b b' : ZMod m) :
    ∑ χ : DirichletCharacter ℂ m, χ b * conj (χ b') =
      if IsUnit b' ∧ b' = b then (m.totient : ℂ) else 0 := by
  by_cases hb' : IsUnit b'
  · have e : ∀ χ : DirichletCharacter ℂ m, χ b * conj (χ b') = χ b'⁻¹ * χ b := fun χ => by
      rw [mls_conj_char χ hb', mul_comm]
    simp_rw [e]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hb' b]
    simp [hb']
  · simp [MulChar.map_nonunit _ hb', hb']

private theorem mls_parseval {m : ℕ} [NeZero m] (c : ZMod m → ℂ) :
    ∑ χ : DirichletCharacter ℂ m, ‖∑ b, χ b * c b‖ ^ 2 =
      (m.totient : ℝ) * ∑ b, if IsUnit b then ‖c b‖ ^ 2 else 0 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', map_sum, map_mul, Finset.sum_mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  have h : ∀ b', ∑ χ : DirichletCharacter ℂ m, χ b * c b * (conj (χ b') * conj (c b')) =
      c b * conj (c b') * (if IsUnit b' ∧ b' = b then (m.totient : ℂ) else 0) := by
    intro b'
    rw [← mls_char_orth b b', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χ _
    ring
  simp_rw [h]
  rw [Finset.sum_eq_single b]
  · by_cases hb : IsUnit b
    · simp only [hb, and_self, ↓reduceIte, Complex.mul_conj']
      push_cast
      ring
    · simp [hb]
  · intro b' _ hb'
    simp [hb']
  · simp

private theorem mls_gauss {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (hχ : χ.IsPrimitive)
    (s : Finset ℕ) (a : ℕ → ℂ) :
    (m : ℝ) * ‖∑ n ∈ s, a n * χ n‖ ^ 2 =
      ‖∑ b : ZMod m, χ b * ∑ n ∈ s, conj (a n) * ZMod.stdAddChar ((n : ZMod m) * b)‖ ^ 2 := by
  have hg : ∀ n : ℕ, ∑ b : ZMod m, χ b * ZMod.stdAddChar ((n : ZMod m) * b) =
      χ⁻¹ (n : ZMod m) * gaussSum χ ZMod.stdAddChar := by
    intro n
    rw [← gaussSum_mulShift_of_isPrimitive _ hχ]
    simp [gaussSum, AddChar.mulShift_apply]
  have h1 : ∑ b : ZMod m, χ b * ∑ n ∈ s, conj (a n) * ZMod.stdAddChar ((n : ZMod m) * b) =
      conj (∑ n ∈ s, a n * χ n) * gaussSum χ ZMod.stdAddChar := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    calc ∑ b : ZMod m, χ b * (conj (a n) * ZMod.stdAddChar ((n : ZMod m) * b))
        = conj (a n) * ∑ b : ZMod m, χ b * ZMod.stdAddChar ((n : ZMod m) * b) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b _
          ring
      _ = conj (a n) * (χ⁻¹ (n : ZMod m) * gaussSum χ ZMod.stdAddChar) := by rw [hg]
      _ = conj (a n * χ n) * gaussSum χ ZMod.stdAddChar := by
          rw [map_mul, ← Complex.star_def, MulChar.star_apply']
          ring
  rw [h1, norm_mul, Complex.norm_conj, DirichletCharacter.norm_gaussSum_stdAddChar hχ, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

private theorem mls_sum_zmod {m : ℕ} [NeZero m] (f : ZMod m → ℝ) :
    ∑ b : ZMod m, f b = ∑ b ∈ range m, f (b : ZMod m) := by
  symm
  refine Finset.sum_bij' (fun b _ => (b : ZMod m)) (fun b _ => b.val) (by simp)
    (fun b _ => by simp [ZMod.val_lt]) (fun b hb => ?_) (fun b _ => by simp) (fun b _ => rfl)
  simp [ZMod.val_cast_of_lt (Finset.mem_range.mp hb)]

private theorem mls_char_bound (m : ℕ) (hm : 1 ≤ m) (s : Finset ℕ) (a : ℕ → ℂ) :
    ((m : ℝ) / m.totient) * ∑ χ ∈ primChars m, ‖∑ n ∈ s, a n * χ n‖ ^ 2 ≤
      ∑ b ∈ (range m).filter (fun b => b.Coprime m),
        ‖∑ n ∈ s, conj (a n) * Complex.exp (2 * π * Complex.I * ((n * b : ℕ) : ℂ) / m)‖ ^ 2 := by
  have : NeZero m := ⟨by omega⟩
  set W : ZMod m → ℂ := fun b => ∑ n ∈ s, conj (a n) * ZMod.stdAddChar ((n : ZMod m) * b)
    with hW
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hφpos : (0 : ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have hstep1 : ∑ χ ∈ primChars m, ‖∑ n ∈ s, a n * χ n‖ ^ 2 =
      (1 / m) * ∑ χ ∈ primChars m, ‖∑ b : ZMod m, χ b * W b‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χ hχ
    have hp : χ.IsPrimitive := by
      classical
      simpa [primChars] using hχ
    rw [← mls_gauss χ hp s a]
    field_simp
  have hstep2 : ∑ χ ∈ primChars m, ‖∑ b : ZMod m, χ b * W b‖ ^ 2 ≤
      ∑ χ : DirichletCharacter ℂ m, ‖∑ b : ZMod m, χ b * W b‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [mls_parseval] at hstep2
  have hstep3 : (∑ b : ZMod m, if IsUnit b then ‖W b‖ ^ 2 else 0) =
      ∑ b ∈ (range m).filter (fun b => b.Coprime m), ‖W (b : ZMod m)‖ ^ 2 := by
    rw [mls_sum_zmod, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b _
    simp only [ZMod.isUnit_iff_coprime]
  have hstep4 : ∀ b : ℕ, W (b : ZMod m) =
      ∑ n ∈ s, conj (a n) * Complex.exp (2 * π * Complex.I * ((n * b : ℕ) : ℂ) / m) := by
    intro b
    simp only [hW]
    apply Finset.sum_congr rfl
    intro n _
    rw [← Nat.cast_mul, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  calc ((m : ℝ) / m.totient) * ∑ χ ∈ primChars m, ‖∑ n ∈ s, a n * χ n‖ ^ 2
      = (1 / m.totient) * ∑ χ ∈ primChars m, ‖∑ b : ZMod m, χ b * W b‖ ^ 2 := by
        rw [hstep1]
        field_simp
    _ ≤ (1 / m.totient) * ((m.totient : ℝ) * ∑ b : ZMod m, if IsUnit b then ‖W b‖ ^ 2 else 0) := by
        gcongr
    _ = ∑ b : ZMod m, if IsUnit b then ‖W b‖ ^ 2 else 0 := by field_simp
    _ = _ := by
        rw [hstep3]
        simp_rw [hstep4]

/-! ### Assembly -/

open MathlibExt.NumberTheory.PrimeCounting in
private theorem mult_large_sieve (Q M₀ N : ℕ) (a : ℕ → ℂ) :
    ∑ m ∈ Icc 1 Q, ((m : ℝ) / m.totient) *
        ∑ χ ∈ primChars m, ‖∑ n ∈ Ico M₀ (M₀ + N), a n * χ n‖ ^ 2
      ≤ ((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Ico M₀ (M₀ + N), ‖a n‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos Q with hQ | hQ
  · subst hQ
    rw [Finset.Icc_eq_empty (by norm_num), Finset.sum_empty]
    positivity
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  set c : ℕ → ℂ := fun j => conj (a (M₀ + j)) with hc
  set S : Finset (Σ _ : ℕ, ℕ) :=
    (Icc 1 Q).sigma (fun m => (range m).filter (fun b => b.Coprime m)) with hS
  set x : S → ℝ := fun r => (r.1.2 : ℝ) / r.1.1 with hx
  set U : (Σ _ : ℕ, ℕ) → ℂ := fun r => ∑ j ∈ range N,
    c j * Complex.exp (((2 * π * (j * ((r.2 : ℝ) / r.1)) : ℝ) : ℂ) * Complex.I) with hU
  have hmemS : ∀ r : S, 1 ≤ r.1.1 ∧ r.1.1 ≤ Q ∧ r.1.2 < r.1.1 ∧ r.1.2.Coprime r.1.1 := by
    intro r
    have h : r.1 ∈ (Icc 1 Q).sigma (fun m => (range m).filter (fun b => b.Coprime m)) := r.2
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at h
    exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩
  -- each modulus: characters to Farey points
  have h1 : ∀ m ∈ Icc 1 Q, ((m : ℝ) / m.totient) *
      ∑ χ ∈ primChars m, ‖∑ n ∈ Ico M₀ (M₀ + N), a n * χ n‖ ^ 2 ≤
        ∑ b ∈ (range m).filter (fun b => b.Coprime m), ‖U ⟨m, b⟩‖ ^ 2 := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    refine (mls_char_bound m hm1 _ a).trans_eq ?_
    apply Finset.sum_congr rfl
    intro b _
    congr 1
    have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    set e₀ : ℂ := Complex.exp (((2 * π * (M₀ * ((b : ℝ) / m)) : ℝ) : ℂ) * Complex.I) with he₀d
    have he₀ : ‖e₀‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    have e : ∑ j ∈ range N, conj (a (M₀ + j)) *
        Complex.exp (2 * π * Complex.I * (((M₀ + j) * b : ℕ) : ℂ) / m) = e₀ * U ⟨m, b⟩ := by
      simp only [hU, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [hc, he₀d]
      rw [show (2 : ℂ) * π * Complex.I * (((M₀ + j) * b : ℕ) : ℂ) / m =
          (((2 * π * (M₀ * ((b : ℝ) / m)) : ℝ) : ℂ) * Complex.I) +
            (((2 * π * (j * ((b : ℝ) / m)) : ℝ) : ℂ) * Complex.I) by
          push_cast
          field_simp, Complex.exp_add]
      ring
    rw [e, norm_mul, he₀, one_mul]
  -- regroup the Farey points
  have h2 : ∑ m ∈ Icc 1 Q, ∑ b ∈ (range m).filter (fun b => b.Coprime m), ‖U ⟨m, b⟩‖ ^ 2 =
      ∑ r : S, ‖U r.1‖ ^ 2 :=
    (Finset.sum_sigma _ _ (fun r => ‖U r‖ ^ 2)).symm.trans
      (Finset.sum_coe_sort S (fun r => ‖U r‖ ^ 2)).symm
  -- separation
  have hsep' : 2 ≤ Q → ∀ r s : S, r ≠ s →
      1 / ((Q : ℝ) * (Q - 1)) ≤ ‖((x r - x s : ℝ) : AddCircle (1 : ℝ))‖ := by
    intro hQ2 r s hrs
    obtain ⟨h1, h2, h3, h4⟩ := hmemS r
    obtain ⟨h1', h2', h3', h4'⟩ := hmemS s
    apply mls_farey_sep hQ2 h1 h2 h1' h2' h3 h3' h4 h4'
    rintro ⟨hm, hb⟩
    exact hrs (Subtype.ext (Sigma.ext hm (heq_of_eq hb)))
  have hsub : Q < 2 → ∀ r s : S, r = s := by
    intro hQ2 r s
    obtain ⟨h1, h2, h3, h4⟩ := hmemS r
    obtain ⟨h1', h2', h3', h4'⟩ := hmemS s
    exact Subtype.ext (Sigma.ext (by omega) (heq_of_eq (by omega)))
  have hsep : ∀ r s : S, r ≠ s → 1 / (Q : ℝ) ^ 2 ≤ ‖((x r - x s : ℝ) : AddCircle (1 : ℝ))‖ := by
    intro r s hrs
    rcases Nat.lt_or_ge Q 2 with hQ2 | hQ2
    · exact absurd (hsub hQ2 r s) hrs
    · have hQ2R : (2 : ℝ) ≤ Q := by exact_mod_cast hQ2
      refine le_trans ?_ (hsep' hQ2 r s hrs)
      rw [one_div_le_one_div (by positivity) (by nlinarith)]
      nlinarith
  -- the Hilbert inequality with constant `Q ^ 2`
  have hH : ∀ z : S → ℂ, ‖∑ r, ∑ s ∈ univ.erase r,
      z r * conj (z s) / (Real.sin (π * (x r - x s)) : ℂ)‖ ≤
        1 * ∑ r, ‖z r‖ ^ 2 / (1 / (Q : ℝ) ^ 2) := by
    intro z
    have hrw : 1 * ∑ r, ‖z r‖ ^ 2 / (1 / (Q : ℝ) ^ 2) = (Q : ℝ) ^ 2 * ∑ r, ‖z r‖ ^ 2 := by
      rw [one_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      field_simp
    rw [hrw]
    rcases Nat.lt_or_ge Q 2 with hQ2 | hQ2
    · have he : ∀ r : S, (univ : Finset S).erase r = ∅ := by
        intro r
        ext s
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false]
        exact fun h => h (hsub hQ2 s r)
      simp only [he, Finset.sum_empty, Finset.sum_const_zero, norm_zero]
      positivity
    · have hQ2R : (2 : ℝ) ≤ Q := by exact_mod_cast hQ2
      have hδ' : 0 < 1 / ((Q : ℝ) * (Q - 1)) := div_pos one_pos (by nlinarith)
      apply mls_hilbert x (fun r s hrs => mls_sin_ne hδ' (hsep' hQ2 r s hrs)) (by positivity)
      intro s
      have hc := mls_csc_sum x hδ' (hsep' hQ2) s
      rw [← Finset.mul_sum]
      simp only [mls_k]
      have hval : 3 * (1 / (3 * (1 / ((Q : ℝ) * (Q - 1))) ^ 2) + 1 / (1 / ((Q : ℝ) * (Q - 1)))) =
          ((Q : ℝ) * (Q - 1)) ^ 2 + 3 * ((Q : ℝ) * (Q - 1)) := by
        field_simp
      have hfin : ((Q : ℝ) * (Q - 1)) ^ 2 + 3 * ((Q : ℝ) * (Q - 1)) ≤ ((Q : ℝ) ^ 2) ^ 2 := by
        nlinarith
      linarith
  -- the additive large sieve
  have hNQ : (0 : ℝ) < N + (Q : ℝ) ^ 2 := by positivity
  have hLS := largeSieve_of_hilbert N x (fun _ => 1 / (Q : ℝ) ^ 2) c (fun _ => by positivity)
    hsep one_pos hH
  have e1 : ((N : ℝ) + 1 / (1 / (Q : ℝ) ^ 2)) = N + (Q : ℝ) ^ 2 := by
    field_simp
  rw [e1, ← Finset.mul_sum, inv_mul_le_iff₀ hNQ] at hLS
  have hc2 : ∑ n ∈ range N, ‖c n‖ ^ 2 = ∑ n ∈ Ico M₀ (M₀ + N), ‖a n‖ ^ 2 := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    simp only [hc, Complex.norm_conj]
  calc ∑ m ∈ Icc 1 Q, ((m : ℝ) / m.totient) *
        ∑ χ ∈ primChars m, ‖∑ n ∈ Ico M₀ (M₀ + N), a n * χ n‖ ^ 2
      ≤ ∑ m ∈ Icc 1 Q, ∑ b ∈ (range m).filter (fun b => b.Coprime m), ‖U ⟨m, b⟩‖ ^ 2 :=
        Finset.sum_le_sum h1
    _ = ∑ r : S, ‖U r.1‖ ^ 2 := h2
    _ ≤ ((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ range N, ‖c n‖ ^ 2 := hLS
    _ = ((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Ico M₀ (M₀ + N), ‖a n‖ ^ 2 := by rw [hc2]

end

end MultiplicativeLargeSieve

section PolyaVinogradov

open Real Finset Filter


/-- Geometric sums on the unit circle. -/
private theorem pv_geom_bound (z : ℂ) (hz : ‖z‖ = 1) (h1 : z ≠ 1) (y : ℕ) :
    ‖∑ n ∈ range y, z ^ n‖ ≤ 2 / ‖z - 1‖ := by
  rw [geom_sum_eq h1, norm_div]
  have h : ‖z ^ y - 1‖ ≤ 2 := by
    calc ‖z ^ y - 1‖ ≤ ‖z ^ y‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hz]; norm_num
  exact div_le_div_of_nonneg_right h (norm_nonneg _)

/-- `sin (π t) ≥ 2 t (1 - t)` on `[0, 1]`. -/
private theorem pv_sin_lower {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    2 * (t * (1 - t)) ≤ Real.sin (π * t) := by
  have hp := Real.pi_pos
  rcases le_total t (1 / 2) with h | h
  · have hs := Real.mul_le_sin (x := π * t) (by positivity) (by nlinarith)
    have e : 2 / π * (π * t) = 2 * t := by field_simp
    nlinarith
  · have hs := Real.mul_le_sin (x := π * (1 - t)) (by nlinarith) (by nlinarith)
    have e : 2 / π * (π * (1 - t)) = 2 * (1 - t) := by field_simp
    have e2 : Real.sin (π * (1 - t)) = Real.sin (π * t) := by
      rw [mul_sub, mul_one, Real.sin_pi_sub]
    nlinarith

/-- The value of the standard additive character as an exponential. -/
private theorem pv_stdAddChar_eq {m : ℕ} [NeZero m] (b : ZMod m) :
    ZMod.stdAddChar b = Complex.exp (Complex.I * ((2 * π * (b.val : ℝ) / m : ℝ) : ℂ)) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  congr 1
  push_cast
  ring

/-- Chord length from `e(k/m)` to `1`. -/
private theorem pv_chord {m : ℕ} [NeZero m] (b : ZMod m) (hb : b ≠ 0) :
    4 * (((b.val : ℝ)) * ((m : ℝ) - b.val)) / (m : ℝ) ^ 2 ≤ ‖ZMod.stdAddChar b - 1‖ := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hk : 0 < b.val := (ZMod.val_pos).mpr hb
  have hkm : b.val < m := ZMod.val_lt b
  have hK : (0 : ℝ) < b.val := by exact_mod_cast hk
  have hKM : (b.val : ℝ) < m := by exact_mod_cast hkm
  rw [pv_stdAddChar_eq, Complex.norm_exp_I_mul_ofReal_sub_one]
  set t : ℝ := (b.val : ℝ) / m with ht
  have t0 : 0 ≤ t := by positivity
  have t1 : t ≤ 1 := by rw [ht, div_le_one hm]; exact hKM.le
  have harg : 2 * π * (b.val : ℝ) / m / 2 = π * t := by rw [ht]; ring
  rw [harg]
  have hs := pv_sin_lower t0 t1
  have hpos : 0 ≤ 2 * Real.sin (π * t) := by nlinarith [mul_nonneg t0 (sub_nonneg.mpr t1)]
  rw [Real.norm_eq_abs, abs_of_nonneg hpos]
  have e : 4 * (((b.val : ℝ)) * ((m : ℝ) - b.val)) / (m : ℝ) ^ 2 = 2 * (2 * (t * (1 - t))) := by
    rw [ht]; field_simp; ring
  rw [e]
  linarith

/-- Bound for the incomplete additive character sum at a nonzero frequency. -/
private theorem pv_inner_bound {m : ℕ} [NeZero m] (b : ZMod m) (hb : b ≠ 0) (y : ℕ) :
    ‖∑ n ∈ range y, ZMod.stdAddChar ((n : ZMod m) * b)‖
      ≤ (m : ℝ) * (((b.val : ℝ))⁻¹ + (((m : ℝ) - b.val))⁻¹) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hk : 0 < b.val := (ZMod.val_pos).mpr hb
  have hkm : b.val < m := ZMod.val_lt b
  have hK : (0 : ℝ) < b.val := by exact_mod_cast hk
  have hKM : (b.val : ℝ) < m := by exact_mod_cast hkm
  have hrw : ∀ n : ℕ, ZMod.stdAddChar ((n : ZMod m) * b) = (ZMod.stdAddChar b) ^ n := by
    intro n
    rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  simp_rw [hrw]
  set z := ZMod.stdAddChar b with hz
  have hch := pv_chord b hb
  rw [← hz] at hch
  have hpos : 0 < 4 * (((b.val : ℝ)) * ((m : ℝ) - b.val)) / (m : ℝ) ^ 2 := by
    have : 0 < (m : ℝ) - b.val := by linarith
    positivity
  have hs : 0 < ‖z - 1‖ := lt_of_lt_of_le hpos hch
  have hz1 : z ≠ 1 := by
    intro h; rw [h, sub_self, norm_zero] at hs; exact lt_irrefl _ hs
  have hn : ‖z‖ = 1 := by
    rw [hz, pv_stdAddChar_eq]
    exact Complex.norm_exp_I_mul_ofReal _
  refine (pv_geom_bound z hn hz1 y).trans ?_
  rw [div_le_iff₀ hs]
  have hMK : 0 < (m : ℝ) - b.val := by linarith
  have key : (m : ℝ) * (((b.val : ℝ))⁻¹ + (((m : ℝ) - b.val))⁻¹)
      = (m : ℝ) ^ 2 / ((b.val : ℝ) * ((m : ℝ) - b.val)) := by
    field_simp; ring
  rw [key]
  have h4 : (m : ℝ) ^ 2 / ((b.val : ℝ) * ((m : ℝ) - b.val))
      * (4 * (((b.val : ℝ)) * ((m : ℝ) - b.val)) / (m : ℝ) ^ 2) = 4 := by
    field_simp
  have hnn : 0 ≤ (m : ℝ) ^ 2 / ((b.val : ℝ) * ((m : ℝ) - b.val)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hch hnn]

/-- Sum of `1 / val b` over `ZMod m` is the harmonic number `H_{m-1}`. -/
private theorem pv_sum_inv_val {m : ℕ} [NeZero m] :
    ∑ b : ZMod m, ((b.val : ℝ))⁻¹ = (harmonic (m - 1) : ℝ) := by
  have h1 : ∑ b : ZMod m, ((b.val : ℝ))⁻¹ = ∑ k ∈ range m, ((k : ℝ))⁻¹ := by
    refine Finset.sum_nbij' (fun b => b.val) (fun k => (k : ZMod m)) ?_ ?_ ?_ ?_ ?_
    · intro b _; simpa using ZMod.val_lt b
    · intro k _; simp
    · intro b _; simp
    · intro k hk; exact ZMod.val_cast_of_lt (by simpa using hk)
    · intro b _; rfl
  rw [h1]
  obtain ⟨n, hn⟩ : ∃ n, m = n + 1 := ⟨m - 1, by have := NeZero.ne m; omega⟩
  subst hn
  rw [sum_range_succ', harmonic]
  push_cast
  simp

/-- The Pólya–Vinogradov inequality. -/
private theorem polya_vinogradov {m : ℕ} (hm : 2 ≤ m) (χ : DirichletCharacter ℂ m)
    (hχ : χ.IsPrimitive) (y : ℕ) :
    ‖∑ n ∈ range y, χ n‖ ≤ 2 * √(m : ℝ) * (1 + Real.log m) := by
  have : NeZero m := ⟨by omega⟩
  have : Fact (1 < m) := ⟨by omega⟩
  set ψ : AddChar (ZMod m) ℂ := ZMod.stdAddChar with hψ
  set τ : ℂ := gaussSum χ⁻¹ ψ with hτ
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hτn : ‖τ‖ = √(m : ℝ) := DirichletCharacter.norm_gaussSum_stdAddChar hχ.inv
  have hsq : 0 < √(m : ℝ) := Real.sqrt_pos.mpr hmR
  -- the Gauss sum identity
  have hid : (∑ n ∈ range y, χ n) * τ
      = ∑ b : ZMod m, χ⁻¹ b * ∑ n ∈ range y, ψ ((n : ZMod m) * b) := by
    have h1 : ∀ n : ℕ, χ (n : ZMod m) * τ = ∑ b : ZMod m, χ⁻¹ b * ψ ((n : ZMod m) * b) := by
      intro n
      have := gaussSum_mulShift_of_isPrimitive ψ hχ.inv (n : ZMod m)
      rw [inv_inv] at this
      rw [hτ, ← this, gaussSum]
      simp [AddChar.mulShift_apply]
    rw [sum_mul]
    simp_rw [h1, mul_sum]
    exact sum_comm
  -- termwise bound
  have hterm : ∀ b : ZMod m, ‖χ⁻¹ b * ∑ n ∈ range y, ψ ((n : ZMod m) * b)‖
      ≤ (m : ℝ) * (((b.val : ℝ))⁻¹ + (((-b).val : ℝ))⁻¹) := by
    intro b
    by_cases hb : b = 0
    · subst hb
      have : χ⁻¹ (0 : ZMod m) = 0 := MulChar.map_nonunit _ not_isUnit_zero
      rw [this, zero_mul, norm_zero]
      positivity
    · have : NeZero b := ⟨hb⟩
      have hneg : ((-b).val : ℝ) = (m : ℝ) - b.val := by
        rw [ZMod.val_neg_of_ne_zero, Nat.cast_sub (ZMod.val_lt b).le]
      rw [hneg, norm_mul]
      have h1 : ‖χ⁻¹ b‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
      have h2 := pv_inner_bound b hb y
      have h3 : 0 ≤ ‖∑ n ∈ range y, ψ ((n : ZMod m) * b)‖ := norm_nonneg _
      calc ‖χ⁻¹ b‖ * ‖∑ n ∈ range y, ψ ((n : ZMod m) * b)‖
          ≤ 1 * ‖∑ n ∈ range y, ψ ((n : ZMod m) * b)‖ := by gcongr
        _ ≤ _ := by rw [one_mul]; exact h2
  -- sum the bounds
  have hneg_sum : ∑ b : ZMod m, (((-b).val : ℝ))⁻¹ = ∑ b : ZMod m, ((b.val : ℝ))⁻¹ :=
    Fintype.sum_equiv (Equiv.neg (ZMod m)) _ _ (fun b => rfl)
  have htot : ‖(∑ n ∈ range y, χ n) * τ‖ ≤ 2 * (m : ℝ) * (harmonic (m - 1) : ℝ) := by
    rw [hid]
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum fun b _ => hterm b).trans ?_
    rw [← mul_sum, sum_add_distrib, hneg_sum, pv_sum_inv_val]
    exact le_of_eq (by ring)
  have hH : (harmonic (m - 1) : ℝ) ≤ 1 + Real.log m := by
    refine (harmonic_le_one_add_log (m - 1)).trans ?_
    have hm1 : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
    have : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
    have := Real.log_le_log hm1 this
    linarith
  rw [norm_mul, hτn] at htot
  have hmsq : (m : ℝ) = √(m : ℝ) * √(m : ℝ) := (Real.mul_self_sqrt hmR.le).symm
  have hlog : 0 ≤ 1 + Real.log m := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ m by exact_mod_cast (show 1 ≤ m by omega))
    linarith
  have : ‖∑ n ∈ range y, χ n‖ * √(m : ℝ) ≤ (2 * √(m : ℝ) * (1 + Real.log m)) * √(m : ℝ) := by
    calc ‖∑ n ∈ range y, χ n‖ * √(m : ℝ) ≤ 2 * (m : ℝ) * (harmonic (m - 1) : ℝ) := htot
      _ ≤ 2 * (m : ℝ) * (1 + Real.log m) := by gcongr
      _ = _ := by
        have e : 2 * √(m : ℝ) * (1 + Real.log m) * √(m : ℝ)
            = 2 * (√(m : ℝ) * √(m : ℝ)) * (1 + Real.log m) := by ring
        rw [e, ← hmsq]
  exact le_of_mul_le_mul_right this hsq

end PolyaVinogradov

section BilinearSums

open Real Finset Filter

/-- The point `c₀ + t i` on the vertical line. -/
private def t2_s (c₀ t : ℝ) : ℂ := (c₀ : ℂ) + (t : ℂ) * Complex.I

/-- The Dirichlet polynomial `∑ f l l^{-s}` on the line, written with `(l⁻¹)^s`. -/
private def t2_dp (f : ℕ → ℂ) (S : Finset ℕ) (c₀ t : ℝ) : ℂ :=
  ∑ l ∈ S, f l * ((((l : ℝ)⁻¹ : ℝ)) : ℂ) ^ t2_s c₀ t

private lemma t2_s_re (c₀ t : ℝ) : (t2_s c₀ t).re = c₀ := by simp [t2_s]

private lemma t2_s_ne_zero {c₀ : ℝ} (hc : 0 < c₀) (t : ℝ) : t2_s c₀ t ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  rw [t2_s_re] at this
  simp at this
  linarith

private lemma t2_s_add_one_ne_zero {c₀ : ℝ} (hc : 0 < c₀) (t : ℝ) : t2_s c₀ t + 1 ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  rw [Complex.add_re, t2_s_re] at this
  simp at this
  linarith

private lemma t2_continuous_s (c₀ : ℝ) : Continuous (fun t : ℝ => t2_s c₀ t) := by
  unfold t2_s; fun_prop

private lemma t2_continuous_cpow {c₀ : ℝ} (hc : 0 < c₀) (b : ℂ) :
    Continuous (fun t : ℝ => b ^ t2_s c₀ t) :=
  (t2_continuous_s c₀).const_cpow (Or.inr (t2_s_ne_zero hc))

private lemma t2_continuous_dp {c₀ : ℝ} (hc : 0 < c₀) (f : ℕ → ℂ) (S : Finset ℕ) :
    Continuous (fun t : ℝ => t2_dp f S c₀ t) := by
  unfold t2_dp
  exact continuous_finsetSum _ (fun l _ => continuous_const.mul (t2_continuous_cpow hc _))

private lemma t2_continuous_riesz {c₀ : ℝ} (hc : 0 < c₀) (y : ℝ) :
    Continuous (fun t : ℝ => PerronKernel.riesz y (t2_s c₀ t)) := by
  unfold PerronKernel.riesz
  refine (t2_continuous_cpow hc _).div ?_ ?_
  · exact (t2_continuous_s c₀).mul ((t2_continuous_s c₀).add continuous_const)
  · intro t
    exact mul_ne_zero (t2_s_ne_zero hc t) (t2_s_add_one_ne_zero hc t)

private lemma t2_norm_cpow {r : ℝ} (hr : 0 < r) (c₀ t : ℝ) :
    ‖((r : ℝ) : ℂ) ^ t2_s c₀ t‖ = r ^ c₀ := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hr, t2_s_re]

private lemma t2_norm_inv_cpow_le {l : ℕ} (hl : 1 ≤ l) {c₀ : ℝ} (hc : 0 ≤ c₀) (t : ℝ) :
    ‖((((l : ℝ)⁻¹ : ℝ)) : ℂ) ^ t2_s c₀ t‖ ≤ 1 := by
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hpos : 0 < ((l : ℝ)⁻¹) := by positivity
  rw [t2_norm_cpow hpos]
  exact Real.rpow_le_one hpos.le (inv_le_one_of_one_le₀ hl') hc

private lemma t2_riesz_factor (x : ℝ) (hx : 0 ≤ x) (l c : ℕ) (s : ℂ) :
    PerronKernel.riesz (x / ((l : ℝ) * c)) s
      = (x : ℂ) ^ s / (s * (s + 1)) * ((((l : ℝ)⁻¹ : ℝ)) : ℂ) ^ s *
          ((((c : ℝ)⁻¹ : ℝ)) : ℂ) ^ s := by
  unfold PerronKernel.riesz
  have h : x / ((l : ℝ) * c) = x * (l : ℝ)⁻¹ * (c : ℝ)⁻¹ := by
    rw [div_eq_mul_inv, mul_inv, mul_assoc]
  rw [h, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity),
    Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx (by positivity)]
  ring

private lemma t2_sum_riesz (x : ℝ) (hx : 0 ≤ x) (S S' : Finset ℕ) (f g : ℕ → ℂ) (s : ℂ) :
    ∑ l ∈ S, ∑ c ∈ S', f l * g c * PerronKernel.riesz (x / ((l : ℝ) * c)) s
      = (x : ℂ) ^ s / (s * (s + 1)) *
          (∑ l ∈ S, f l * ((((l : ℝ)⁻¹ : ℝ)) : ℂ) ^ s) *
          (∑ c ∈ S', g c * ((((c : ℝ)⁻¹ : ℝ)) : ℂ) ^ s) := by
  rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [t2_riesz_factor x hx]
  ring

private lemma t2_normsq_le (c₀ t : ℝ) (hc : 0 ≤ c₀) :
    c₀ ^ 2 + t ^ 2 ≤ ‖t2_s c₀ t‖ * ‖t2_s c₀ t + 1‖ := by
  have h1 : ‖t2_s c₀ t‖ ^ 2 = c₀ ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [t2_s]; ring
  have h2 : ‖t2_s c₀ t + 1‖ ^ 2 = (c₀ + 1) ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [t2_s]; ring
  have h3 : ‖t2_s c₀ t‖ ≤ ‖t2_s c₀ t + 1‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [h1, h2]; nlinarith
  calc c₀ ^ 2 + t ^ 2 = ‖t2_s c₀ t‖ * ‖t2_s c₀ t‖ := by rw [← h1]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)

private lemma t2_kernel_integral_le {c₀ : ℝ} (hc : 0 < c₀) (T : ℝ) :
    ∫ t in (-T)..T, 1 / (c₀ ^ 2 + t ^ 2) ≤ π / c₀ := by
  have h1 : ∀ t : ℝ, 1 / (c₀ ^ 2 + t ^ 2) = c₀⁻¹ * (c₀⁻¹ * (1 / (1 + (t / c₀) ^ 2))) := by
    intro t
    field_simp
  simp_rw [h1]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have h2 := intervalIntegral.integral_comp_div (a := -T) (b := T)
    (f := fun u : ℝ => 1 / (1 + u ^ 2)) hc.ne'
  rw [h2, integral_one_div_one_add_sq, smul_eq_mul]
  have h3 := arctan_lt_pi_div_two (T / c₀)
  have h4 := neg_pi_div_two_lt_arctan (-T / c₀)
  have h5 : ∀ X : ℝ, c₀⁻¹ * (c₀⁻¹ * (c₀ * X)) = X / c₀ := by
    intro X; field_simp
  rw [h5]
  exact div_le_div_of_nonneg_right (by linarith) hc.le

private lemma t2_perron_bilinear {x c₀ T : ℝ} (hx : 0 < x) (hc : 0 < c₀) (hc2 : c₀ ≤ 2) (hT : 4 ≤ T)
    (S S' : Finset ℕ) (hS : ∀ l ∈ S, 1 ≤ l) (hS' : ∀ c ∈ S', 1 ≤ c) (f g : ℕ → ℂ) :
    ‖(2 * π : ℂ) * ∑ l ∈ S, ∑ c ∈ S', f l * g c * ((max (1 - ((l : ℝ) * c) / x) 0 : ℝ) : ℂ)
       - ∫ t in (-T)..T, (x : ℂ) ^ t2_s c₀ t / (t2_s c₀ t * (t2_s c₀ t + 1)) *
            t2_dp f S c₀ t * t2_dp g S' c₀ t‖
    ≤ ∑ l ∈ S, ∑ c ∈ S', ‖f l‖ * ‖g c‖ * (12 * (x / ((l : ℝ) * c)) ^ c₀ / T) := by
  have hint : ∀ t : ℝ, (x : ℂ) ^ t2_s c₀ t / (t2_s c₀ t * (t2_s c₀ t + 1)) *
      t2_dp f S c₀ t * t2_dp g S' c₀ t
      = ∑ l ∈ S, ∑ c ∈ S', f l * g c * PerronKernel.riesz (x / ((l : ℝ) * c)) (t2_s c₀ t) := by
    intro t; rw [t2_sum_riesz x hx.le]; rfl
  rw [intervalIntegral.integral_congr (fun t _ => hint t)]
  have hcont1 : ∀ l c : ℕ, Continuous (fun t : ℝ =>
      f l * g c * PerronKernel.riesz (x / ((l : ℝ) * c)) (t2_s c₀ t)) :=
    fun l c => continuous_const.mul (t2_continuous_riesz hc _)
  have hcont : ∀ l : ℕ, Continuous (fun t : ℝ =>
      ∑ c ∈ S', f l * g c * PerronKernel.riesz (x / ((l : ℝ) * c)) (t2_s c₀ t)) :=
    fun l => continuous_finsetSum _ (fun c _ => hcont1 l c)
  rw [intervalIntegral.integral_finsetSum (fun l _ => (hcont l).intervalIntegrable _ _)]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
  rw [intervalIntegral.integral_finsetSum (fun c _ => (hcont1 l c).intervalIntegrable _ _)]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c hc' => ?_)
  rw [intervalIntegral.integral_const_mul]
  have hl1 : (0 : ℝ) < l := by exact_mod_cast hS l hl
  have hc1 : (0 : ℝ) < c := by exact_mod_cast hS' c hc'
  have hy : 0 < x / ((l : ℝ) * c) := div_pos hx (mul_pos hl1 hc1)
  have hP := PerronKernel.smoothed_perron hy hc hc2 hT
  have hmax : 1 - 1 / (x / ((l : ℝ) * c)) = 1 - (l : ℝ) * c / x := by
    field_simp
  rw [hmax] at hP
  have hV : ∫ t in (-T)..T, PerronKernel.riesz (x / ((l : ℝ) * c)) (t2_s c₀ t)
      = PerronKernel.vertical (PerronKernel.riesz (x / ((l : ℝ) * c))) c₀ T := rfl
  rw [hV]
  calc _ = ‖f l * g c * (PerronKernel.vertical (PerronKernel.riesz (x / ((l : ℝ) * c))) c₀ T
          - 2 * π * ((max (1 - (l : ℝ) * c / x) 0 : ℝ) : ℂ))‖ := by
        rw [← norm_neg]; congr 1; ring
    _ = ‖f l‖ * ‖g c‖ * ‖PerronKernel.vertical (PerronKernel.riesz (x / ((l : ℝ) * c))) c₀ T
          - 2 * π * ((max (1 - (l : ℝ) * c / x) 0 : ℝ) : ℂ)‖ := by
        rw [norm_mul, norm_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hP (by positivity)

private lemma t2_norm_integral_le {x c₀ T : ℝ} (hx : 0 < x) (hc : 0 < c₀) (hT : 0 ≤ T)
    (A B : ℝ → ℂ) (hA : Continuous A) (hB : Continuous B) :
    ‖∫ t in (-T)..T, (x : ℂ) ^ t2_s c₀ t / (t2_s c₀ t * (t2_s c₀ t + 1)) * A t * B t‖
      ≤ ∫ t in (-T)..T, x ^ c₀ / (c₀ ^ 2 + t ^ 2) * (‖A t‖ * ‖B t‖) := by
  refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) (Filter.Eventually.of_forall
    fun t _ => ?_) ?_
  · have hpos : 0 < c₀ ^ 2 + t ^ 2 := by positivity
    rw [norm_mul, norm_mul, norm_div, norm_mul, t2_norm_cpow hx, mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) hpos (t2_normsq_le c₀ t hc.le)
  · refine Continuous.intervalIntegrable ?_ _ _
    refine Continuous.mul ?_ ((continuous_norm.comp hA).mul (continuous_norm.comp hB))
    exact continuous_const.div (by fun_prop) (fun t => by positivity)

private lemma t2_cs {ι : Type*} {κ : ι → Type*} (s : Finset ι) (t : ∀ i, Finset (κ i)) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (u v : ∀ i, κ i → ℝ) :
    ∑ i ∈ s, w i * ∑ j ∈ t i, u i j * v i j
      ≤ √(∑ i ∈ s, w i * ∑ j ∈ t i, u i j ^ 2) * √(∑ i ∈ s, w i * ∑ j ∈ t i, v i j ^ 2) := by
  calc ∑ i ∈ s, w i * ∑ j ∈ t i, u i j * v i j
      ≤ ∑ i ∈ s, √(w i * ∑ j ∈ t i, u i j ^ 2) * √(w i * ∑ j ∈ t i, v i j ^ 2) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Real.sqrt_mul (hw i hi), Real.sqrt_mul (hw i hi)]
        have h1 := Real.sum_mul_le_sqrt_mul_sqrt (t i) (u i) (v i)
        have h2 := Real.mul_self_sqrt (hw i hi)
        calc w i * ∑ j ∈ t i, u i j * v i j
            ≤ w i * (√(∑ j ∈ t i, u i j ^ 2) * √(∑ j ∈ t i, v i j ^ 2)) :=
              mul_le_mul_of_nonneg_left h1 (hw i hi)
          _ = (√(w i) * √(w i)) * (√(∑ j ∈ t i, u i j ^ 2) * √(∑ j ∈ t i, v i j ^ 2)) := by
              rw [h2]
          _ = _ := by ring
    _ ≤ √(∑ i ∈ s, √(w i * ∑ j ∈ t i, u i j ^ 2) ^ 2) *
          √(∑ i ∈ s, √(w i * ∑ j ∈ t i, v i j ^ 2) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by
        congr 2
        · refine Finset.sum_congr rfl fun i hi => Real.sq_sqrt ?_
          exact mul_nonneg (hw i hi) (Finset.sum_nonneg fun j _ => sq_nonneg _)
        · refine Finset.sum_congr rfl fun i hi => Real.sq_sqrt ?_
          exact mul_nonneg (hw i hi) (Finset.sum_nonneg fun j _ => sq_nonneg _)

private lemma t2_mls (Q L₀ L₁ : ℕ) (a : ℕ → ℂ) :
    ∑ m ∈ Icc 1 Q, ((m : ℝ) / m.totient) *
        ∑ χ ∈ primChars m, ‖∑ l ∈ Ioc L₀ L₁, a l * χ l‖ ^ 2
      ≤ ((L₁ : ℝ) - L₀ + (Q : ℝ) ^ 2) * ∑ l ∈ Ioc L₀ L₁, ‖a l‖ ^ 2 := by
  rcases le_or_gt L₀ L₁ with h | h
  · have hI : Ioc L₀ L₁ = Ico (L₀ + 1) (L₀ + 1 + (L₁ - L₀)) := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
    rw [hI]
    have := mult_large_sieve Q (L₀ + 1) (L₁ - L₀) a
    rw [Nat.cast_sub h] at this
    exact this
  · have hI : Ioc L₀ L₁ = ∅ := Finset.Ioc_eq_empty (by omega)
    simp [hI]

private lemma t2_dp_twist {m : ℕ} (χ : DirichletCharacter ℂ m) (a : ℕ → ℂ) (S : Finset ℕ) (c₀ t :
    ℝ) :
    t2_dp (fun l => a l * χ l) S c₀ t
      = ∑ l ∈ S, (a l * ((((l : ℝ)⁻¹ : ℝ)) : ℂ) ^ t2_s c₀ t) * χ l := by
  unfold t2_dp
  exact Finset.sum_congr rfl fun l _ => by ring

private lemma t2_mls_dp (Q L₀ L₁ : ℕ) (a : ℕ → ℂ) {c₀ : ℝ} (hc : 0 ≤ c₀) (t : ℝ) :
    ∑ m ∈ Icc 1 Q, ((m : ℝ) / m.totient) *
        ∑ χ ∈ primChars m, ‖t2_dp (fun l => a l * χ l) (Ioc L₀ L₁) c₀ t‖ ^ 2
      ≤ ((L₁ : ℝ) - L₀ + (Q : ℝ) ^ 2) * ∑ l ∈ Ioc L₀ L₁, ‖a l‖ ^ 2 := by
  rcases le_or_gt L₀ L₁ with h | h
  · simp_rw [t2_dp_twist]
    refine (t2_mls Q L₀ L₁ _).trans (mul_le_mul_of_nonneg_left ?_ ?_)
    · refine Finset.sum_le_sum fun l hl => ?_
      have hl1 : 1 ≤ l := by simp only [Finset.mem_Ioc] at hl; omega
      rw [norm_mul, mul_pow]
      have h1 := t2_norm_inv_cpow_le hl1 hc t
      have h2 : ‖((((l : ℝ)⁻¹ : ℝ)) : ℂ) ^ t2_s c₀ t‖ ^ 2 ≤ 1 := by
        rw [sq]; nlinarith [norm_nonneg ((((l : ℝ)⁻¹ : ℝ) : ℂ) ^ t2_s c₀ t)]
      nlinarith [sq_nonneg ‖a l‖]
    · have : (L₀ : ℝ) ≤ L₁ := by exact_mod_cast h
      positivity
  · have hI : Ioc L₀ L₁ = ∅ := Finset.Ioc_eq_empty (by omega)
    simp [hI, t2_dp]

private lemma t2_pointwise (Q L₀ L₁ K₀ K₁ : ℕ) (a b : ℕ → ℂ) {c₀ : ℝ} (hc : 0 ≤ c₀) (t : ℝ) :
    ∑ m ∈ Icc 1 Q, ((m : ℝ) / m.totient) * ∑ χ ∈ primChars m,
        ‖t2_dp (fun l => a l * χ l) (Ioc L₀ L₁) c₀ t‖ *
          ‖t2_dp (fun c => b c * χ c) (Ioc K₀ K₁) c₀ t‖
      ≤ √(((L₁ : ℝ) - L₀ + (Q : ℝ) ^ 2) * ∑ l ∈ Ioc L₀ L₁, ‖a l‖ ^ 2) *
        √(((K₁ : ℝ) - K₀ + (Q : ℝ) ^ 2) * ∑ c ∈ Ioc K₀ K₁, ‖b c‖ ^ 2) := by
  refine (t2_cs (Icc 1 Q) (fun m => primChars m) (fun m => (m : ℝ) / m.totient)
    (fun m _ => by positivity) _ _).trans ?_
  exact mul_le_mul (Real.sqrt_le_sqrt (t2_mls_dp Q L₀ L₁ a hc t))
    (Real.sqrt_le_sqrt (t2_mls_dp Q K₀ K₁ b hc t)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

private lemma t2_per_char {x c₀ T : ℝ} (hx : 0 < x) (hc : 0 < c₀) (hc2 : c₀ ≤ 2) (hT : 4 ≤ T)
    (L₀ L₁ K₀ K₁ : ℕ) (a b : ℕ → ℂ) {m : ℕ} (χ : DirichletCharacter ℂ m) :
    2 * π * ‖∑ l ∈ Ioc L₀ L₁, ∑ c ∈ Ioc K₀ K₁,
          a l * b c * χ l * χ c * ((max (1 - ((l : ℝ) * c) / x) 0 : ℝ) : ℂ)‖
      ≤ (∫ t in (-T)..T, x ^ c₀ / (c₀ ^ 2 + t ^ 2) *
            (‖t2_dp (fun l => a l * χ l) (Ioc L₀ L₁) c₀ t‖ *
              ‖t2_dp (fun c => b c * χ c) (Ioc K₀ K₁) c₀ t‖))
        + (∑ l ∈ Ioc L₀ L₁, ∑ c ∈ Ioc K₀ K₁,
            ‖a l‖ * ‖b c‖ * (12 * (x / ((l : ℝ) * c)) ^ c₀)) / T := by
  set f : ℕ → ℂ := fun l => a l * χ l with hf
  set g : ℕ → ℂ := fun c => b c * χ c with hg
  have hS : ∑ l ∈ Ioc L₀ L₁, ∑ c ∈ Ioc K₀ K₁,
        a l * b c * χ l * χ c * ((max (1 - ((l : ℝ) * c) / x) 0 : ℝ) : ℂ)
      = ∑ l ∈ Ioc L₀ L₁, ∑ c ∈ Ioc K₀ K₁,
        f l * g c * ((max (1 - ((l : ℝ) * c) / x) 0 : ℝ) : ℂ) :=
    Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun c _ => by simp only [hf, hg]; ring
  rw [hS]
  have hIoc : ∀ (A B : ℕ), ∀ l ∈ Ioc A B, 1 ≤ l := fun A B l hl => by
    simp only [Finset.mem_Ioc] at hl; omega
  have h1 := t2_perron_bilinear hx hc hc2 hT (Ioc L₀ L₁) (Ioc K₀ K₁) (hIoc _ _) (hIoc _ _) f g
  have h2 := t2_norm_integral_le hx hc (by linarith : (0 : ℝ) ≤ T) _ _
    (t2_continuous_dp hc f (Ioc L₀ L₁)) (t2_continuous_dp hc g (Ioc K₀ K₁))
  set Sm := ∑ l ∈ Ioc L₀ L₁, ∑ c ∈ Ioc K₀ K₁,
        f l * g c * ((max (1 - ((l : ℝ) * c) / x) 0 : ℝ) : ℂ)
  set I := ∫ t in (-T)..T, (x : ℂ) ^ t2_s c₀ t / (t2_s c₀ t * (t2_s c₀ t + 1)) *
            t2_dp f (Ioc L₀ L₁) c₀ t * t2_dp g (Ioc K₀ K₁) c₀ t
  have h3 : ∑ l ∈ Ioc L₀ L₁, ∑ c ∈ Ioc K₀ K₁, ‖f l‖ * ‖g c‖ * (12 * (x / ((l : ℝ) * c)) ^ c₀ / T)
      ≤ (∑ l ∈ Ioc L₀ L₁, ∑ c ∈ Ioc K₀ K₁,
            ‖a l‖ * ‖b c‖ * (12 * (x / ((l : ℝ) * c)) ^ c₀)) / T := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun c _ => ?_
    have hfl : ‖f l‖ ≤ ‖a l‖ := by
      simp only [hf, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)
    have hgc : ‖g c‖ ≤ ‖b c‖ := by
      simp only [hg, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)
    have hT0 : 0 < T := by linarith
    have hk : 0 ≤ 12 * (x / ((l : ℝ) * c)) ^ c₀ / T := by positivity
    rw [mul_div_assoc (‖a l‖ * ‖b c‖)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hfl hgc (norm_nonneg _) (norm_nonneg _)) hk
  have h2pi : 2 * π * ‖Sm‖ = ‖(2 * π : ℂ) * Sm‖ := by
    rw [norm_mul]
    congr 1
    simp [abs_of_pos Real.pi_pos]
  rw [h2pi]
  calc ‖(2 * π : ℂ) * Sm‖ = ‖((2 * π : ℂ) * Sm - I) + I‖ := by rw [sub_add_cancel]
    _ ≤ ‖(2 * π : ℂ) * Sm - I‖ + ‖I‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [add_comm]
      exact add_le_add h2 (h1.trans h3)

private lemma t2_sum_integral {ι : Type*} {κ : ι → Type*} (s : Finset ι) (tt : ∀ i, Finset (κ i))
    (w : ι → ℝ) (h : ∀ i, κ i → ℝ → ℝ) (hc : ∀ i j, Continuous (h i j)) (a b : ℝ) :
    ∑ i ∈ s, w i * ∑ j ∈ tt i, ∫ t in a..b, h i j t
      = ∫ t in a..b, ∑ i ∈ s, w i * ∑ j ∈ tt i, h i j t := by
  have hc' : ∀ i, Continuous (fun t => w i * ∑ j ∈ tt i, h i j t) := fun i =>
    continuous_const.mul (continuous_finsetSum _ fun j _ => hc i j)
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hc' i).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun j _ => (hc i j).intervalIntegrable _ _)]

private lemma t2_continuous_h {x c₀ : ℝ} (hc : 0 < c₀) (L₀ L₁ K₀ K₁ : ℕ) (a b : ℕ → ℂ) {m : ℕ}
    (χ : DirichletCharacter ℂ m) :
    Continuous (fun t : ℝ => x ^ c₀ / (c₀ ^ 2 + t ^ 2) *
      (‖t2_dp (fun l => a l * χ l) (Ioc L₀ L₁) c₀ t‖ *
        ‖t2_dp (fun c => b c * χ c) (Ioc K₀ K₁) c₀ t‖)) := by
  refine Continuous.mul ?_ ((continuous_norm.comp (t2_continuous_dp hc _ _)).mul
    (continuous_norm.comp (t2_continuous_dp hc _ _)))
  exact continuous_const.div (by fun_prop) (fun t => by positivity)

private lemma t2_total {x c₀ T : ℝ} (hx : 0 < x) (hc : 0 < c₀) (hc2 : c₀ ≤ 2) (hT : 4 ≤ T)
    (Q L₀ L₁ K₀ K₁ : ℕ) (a b : ℕ → ℂ) :
    2 * π * ∑ m ∈ Icc 1 Q, ((m : ℝ) / m.totient) * ∑ χ ∈ primChars m,
        ‖∑ l ∈ Ioc L₀ L₁, ∑ c ∈ Ioc K₀ K₁,
          a l * b c * χ l * χ c * ((max (1 - ((l : ℝ) * c) / x) 0 : ℝ) : ℂ)‖
      ≤ x ^ c₀ * (√(((L₁ : ℝ) - L₀ + (Q : ℝ) ^ 2) * ∑ l ∈ Ioc L₀ L₁, ‖a l‖ ^ 2) *
            √(((K₁ : ℝ) - K₀ + (Q : ℝ) ^ 2) * ∑ c ∈ Ioc K₀ K₁, ‖b c‖ ^ 2)) * (π / c₀)
        + (∑ l ∈ Ioc L₀ L₁, ∑ c ∈ Ioc K₀ K₁,
            ‖a l‖ * ‖b c‖ * (12 * (x / ((l : ℝ) * c)) ^ c₀)) *
          (∑ m ∈ Icc 1 Q, ((m : ℝ) / m.totient) * ((primChars m).card : ℝ)) / T := by
  set R := √(((L₁ : ℝ) - L₀ + (Q : ℝ) ^ 2) * ∑ l ∈ Ioc L₀ L₁, ‖a l‖ ^ 2) *
            √(((K₁ : ℝ) - K₀ + (Q : ℝ) ^ 2) * ∑ c ∈ Ioc K₀ K₁, ‖b c‖ ^ 2) with hR
  set D := ∑ l ∈ Ioc L₀ L₁, ∑ c ∈ Ioc K₀ K₁,
            ‖a l‖ * ‖b c‖ * (12 * (x / ((l : ℝ) * c)) ^ c₀) with hD
  set W := ∑ m ∈ Icc 1 Q, ((m : ℝ) / m.totient) * ((primChars m).card : ℝ) with hW
  have hw : ∀ m ∈ Icc 1 Q, 0 ≤ (m : ℝ) / m.totient := fun m _ => by positivity
  have step1 : 2 * π * ∑ m ∈ Icc 1 Q, ((m : ℝ) / m.totient) * ∑ χ ∈ primChars m,
        ‖∑ l ∈ Ioc L₀ L₁, ∑ c ∈ Ioc K₀ K₁,
          a l * b c * χ l * χ c * ((max (1 - ((l : ℝ) * c) / x) 0 : ℝ) : ℂ)‖
      ≤ ∑ m ∈ Icc 1 Q, ((m : ℝ) / m.totient) * ∑ χ ∈ primChars m,
          ((∫ t in (-T)..T, x ^ c₀ / (c₀ ^ 2 + t ^ 2) *
            (‖t2_dp (fun l => a l * χ l) (Ioc L₀ L₁) c₀ t‖ *
              ‖t2_dp (fun c => b c * χ c) (Ioc K₀ K₁) c₀ t‖)) + D / T) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [mul_left_comm, Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ =>
      t2_per_char hx hc hc2 hT L₀ L₁ K₀ K₁ a b χ) (hw m hm)
  have step2 : ∑ m ∈ Icc 1 Q, ((m : ℝ) / m.totient) * ∑ χ ∈ primChars m,
          ((∫ t in (-T)..T, x ^ c₀ / (c₀ ^ 2 + t ^ 2) *
            (‖t2_dp (fun l => a l * χ l) (Ioc L₀ L₁) c₀ t‖ *
              ‖t2_dp (fun c => b c * χ c) (Ioc K₀ K₁) c₀ t‖)) + D / T)
      = ∑ m ∈ Icc 1 Q, ((m : ℝ) / m.totient) * ∑ χ ∈ primChars m,
          (∫ t in (-T)..T, x ^ c₀ / (c₀ ^ 2 + t ^ 2) *
            (‖t2_dp (fun l => a l * χ l) (Ioc L₀ L₁) c₀ t‖ *
              ‖t2_dp (fun c => b c * χ c) (Ioc K₀ K₁) c₀ t‖)) + D * W / T := by
    simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul]
    congr 1
    have key : ∀ D' T' : ℝ, ∑ m ∈ Icc 1 Q, ((m : ℝ) / m.totient) *
        (((primChars m).card : ℝ) * (D' / T')) = D' * W / T' := by
      intro D' T'
      rw [hW, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun m _ => by ring
    exact key D T
  have step3 : ∑ m ∈ Icc 1 Q, ((m : ℝ) / m.totient) * ∑ χ ∈ primChars m,
          (∫ t in (-T)..T, x ^ c₀ / (c₀ ^ 2 + t ^ 2) *
            (‖t2_dp (fun l => a l * χ l) (Ioc L₀ L₁) c₀ t‖ *
              ‖t2_dp (fun c => b c * χ c) (Ioc K₀ K₁) c₀ t‖))
      = ∫ t in (-T)..T, ∑ m ∈ Icc 1 Q, ((m : ℝ) / m.totient) * ∑ χ ∈ primChars m,
          x ^ c₀ / (c₀ ^ 2 + t ^ 2) *
            (‖t2_dp (fun l => a l * χ l) (Ioc L₀ L₁) c₀ t‖ *
              ‖t2_dp (fun c => b c * χ c) (Ioc K₀ K₁) c₀ t‖) :=
    t2_sum_integral (Icc 1 Q) (fun m => primChars m) (fun m => (m : ℝ) / m.totient)
      (fun m χ t => x ^ c₀ / (c₀ ^ 2 + t ^ 2) *
        (‖t2_dp (fun l => a l * χ l) (Ioc L₀ L₁) c₀ t‖ *
          ‖t2_dp (fun c => b c * χ c) (Ioc K₀ K₁) c₀ t‖))
      (fun m χ => t2_continuous_h hc L₀ L₁ K₀ K₁ a b χ) (-T) T
  have hR0 : 0 ≤ R := by positivity
  have hcontL : Continuous (fun t : ℝ => ∑ m ∈ Icc 1 Q, ((m : ℝ) / m.totient) *
      ∑ χ ∈ primChars m, x ^ c₀ / (c₀ ^ 2 + t ^ 2) *
        (‖t2_dp (fun l => a l * χ l) (Ioc L₀ L₁) c₀ t‖ *
          ‖t2_dp (fun c => b c * χ c) (Ioc K₀ K₁) c₀ t‖)) :=
    continuous_finsetSum _ fun m _ => continuous_const.mul
      (continuous_finsetSum _ fun χ _ => t2_continuous_h hc L₀ L₁ K₀ K₁ a b χ)
  have hcontR : Continuous (fun t : ℝ => (x ^ c₀ * R) * (1 / (c₀ ^ 2 + t ^ 2))) :=
    continuous_const.mul (continuous_const.div (by fun_prop) (fun t => by positivity))
  have step4 : ∫ t in (-T)..T, ∑ m ∈ Icc 1 Q, ((m : ℝ) / m.totient) * ∑ χ ∈ primChars m,
          x ^ c₀ / (c₀ ^ 2 + t ^ 2) *
            (‖t2_dp (fun l => a l * χ l) (Ioc L₀ L₁) c₀ t‖ *
              ‖t2_dp (fun c => b c * χ c) (Ioc K₀ K₁) c₀ t‖)
      ≤ ∫ t in (-T)..T, (x ^ c₀ * R) * (1 / (c₀ ^ 2 + t ^ 2)) := by
    refine intervalIntegral.integral_mono_on (by linarith) (hcontL.intervalIntegrable _ _)
      (hcontR.intervalIntegrable _ _) fun t _ => ?_
    have hp := t2_pointwise Q L₀ L₁ K₀ K₁ a b hc.le t
    have hk : 0 ≤ x ^ c₀ / (c₀ ^ 2 + t ^ 2) := by positivity
    have heq : ∑ m ∈ Icc 1 Q, ((m : ℝ) / m.totient) * ∑ χ ∈ primChars m,
          x ^ c₀ / (c₀ ^ 2 + t ^ 2) *
            (‖t2_dp (fun l => a l * χ l) (Ioc L₀ L₁) c₀ t‖ *
              ‖t2_dp (fun c => b c * χ c) (Ioc K₀ K₁) c₀ t‖)
        = x ^ c₀ / (c₀ ^ 2 + t ^ 2) * ∑ m ∈ Icc 1 Q, ((m : ℝ) / m.totient) *
            ∑ χ ∈ primChars m, ‖t2_dp (fun l => a l * χ l) (Ioc L₀ L₁) c₀ t‖ *
              ‖t2_dp (fun c => b c * χ c) (Ioc K₀ K₁) c₀ t‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.mul_sum]
      ring
    rw [heq]
    calc _ ≤ x ^ c₀ / (c₀ ^ 2 + t ^ 2) * R := mul_le_mul_of_nonneg_left hp hk
      _ = _ := by ring
  have step5 : ∫ t in (-T)..T, (x ^ c₀ * R) * (1 / (c₀ ^ 2 + t ^ 2)) ≤ x ^ c₀ * R * (π / c₀) := by
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (t2_kernel_integral_le hc T) (by positivity)
  rw [mul_div_assoc] at step2 ⊢
  linarith

private theorem type_II (x : ℝ) (hx : 2 ≤ x) (Q L₀ L₁ K₀ K₁ : ℕ) (a b : ℕ → ℂ) :
    ∑ m ∈ Icc 1 Q, ((m : ℝ) / m.totient) * ∑ χ ∈ primChars m,
        ‖∑ l ∈ Ioc L₀ L₁, ∑ c ∈ Ioc K₀ K₁,
          a l * b c * χ l * χ c * ((max (1 - ((l : ℝ) * c) / x) 0 : ℝ) : ℂ)‖
      ≤ 10 * Real.log x * √((L₁ : ℝ) - L₀ + (Q : ℝ) ^ 2) * √((K₁ : ℝ) - K₀ + (Q : ℝ) ^ 2) *
          √(∑ l ∈ Ioc L₀ L₁, ‖a l‖ ^ 2) * √(∑ c ∈ Ioc K₀ K₁, ‖b c‖ ^ 2) := by
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2 : 1 / 2 ≤ Real.log x := by
    have h1 := Real.log_le_log (by norm_num) hx
    have h2 := Real.log_two_gt_d9
    linarith
  have hc : 0 < 1 / Real.log x := by positivity
  have hc2 : 1 / Real.log x ≤ 2 := by
    rw [div_le_iff₀ hlog]; linarith
  have hxc : x ^ (1 / Real.log x) = Real.exp 1 := by
    rw [Real.rpow_def_of_pos hx0, mul_one_div_cancel hlog.ne']
  have hpic : π / (1 / Real.log x) = π * Real.log x := by field_simp
  set LHS := ∑ m ∈ Icc 1 Q, ((m : ℝ) / m.totient) * ∑ χ ∈ primChars m,
        ‖∑ l ∈ Ioc L₀ L₁, ∑ c ∈ Ioc K₀ K₁,
          a l * b c * χ l * χ c * ((max (1 - ((l : ℝ) * c) / x) 0 : ℝ) : ℂ)‖ with hLHS
  set R := √(((L₁ : ℝ) - L₀ + (Q : ℝ) ^ 2) * ∑ l ∈ Ioc L₀ L₁, ‖a l‖ ^ 2) *
            √(((K₁ : ℝ) - K₀ + (Q : ℝ) ^ 2) * ∑ c ∈ Ioc K₀ K₁, ‖b c‖ ^ 2) with hR
  set E := (∑ l ∈ Ioc L₀ L₁, ∑ c ∈ Ioc K₀ K₁,
            ‖a l‖ * ‖b c‖ * (12 * (x / ((l : ℝ) * c)) ^ (1 / Real.log x))) *
          (∑ m ∈ Icc 1 Q, ((m : ℝ) / m.totient) * ((primChars m).card : ℝ)) with hE
  have hmain : ∀ T : ℝ, 4 ≤ T → 2 * π * LHS ≤ Real.exp 1 * R * (π * Real.log x) + E / T := by
    intro T hT
    have h := t2_total hx0 hc hc2 hT Q L₀ L₁ K₀ K₁ a b
    rw [hxc, hpic] at h
    exact h
  have hE0 : 0 ≤ E := by
    rw [hE]
    refine mul_nonneg (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun c _ => by positivity)
      (Finset.sum_nonneg fun m _ => by positivity)
  have hR0 : 0 ≤ R := by positivity
  have key : LHS ≤ Real.exp 1 / 2 * Real.log x * R := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hpe : 0 < 2 * π * ε := by positivity
    set T := max 4 (E / (2 * π * ε)) with hT
    have hT4 : 4 ≤ T := le_max_left _ _
    have hTpos : 0 < T := by linarith
    have hET : E / T ≤ 2 * π * ε := by
      rw [div_le_iff₀ hTpos]
      have h1 : E / (2 * π * ε) ≤ T := le_max_right _ _
      rw [div_le_iff₀ hpe] at h1
      linarith
    have h := hmain T hT4
    have h2 : 2 * π * LHS ≤ 2 * π * (Real.exp 1 / 2 * Real.log x * R + ε) := by
      calc 2 * π * LHS ≤ Real.exp 1 * R * (π * Real.log x) + E / T := h
        _ ≤ Real.exp 1 * R * (π * Real.log x) + 2 * π * ε := by linarith
        _ = _ := by ring
    exact le_of_mul_le_mul_left h2 (by positivity)
  have he : Real.exp 1 / 2 ≤ 10 := by
    have := Real.exp_one_lt_d9
    linarith
  have hfin : Real.exp 1 / 2 * Real.log x * R ≤ 10 * Real.log x * R :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hlog.le) hR0
  have hReq : R = √((L₁ : ℝ) - L₀ + (Q : ℝ) ^ 2) * √(∑ l ∈ Ioc L₀ L₁, ‖a l‖ ^ 2) *
      (√((K₁ : ℝ) - K₀ + (Q : ℝ) ^ 2) * √(∑ c ∈ Ioc K₀ K₁, ‖b c‖ ^ 2)) := by
    rw [hR, Real.sqrt_mul' _ (Finset.sum_nonneg fun l _ => sq_nonneg _),
      Real.sqrt_mul' _ (Finset.sum_nonneg fun c _ => sq_nonneg _)]
  calc LHS ≤ 10 * Real.log x * R := key.trans hfin
    _ = _ := by rw [hReq]; ring

end BilinearSums

section VaughanIdentity

open Real Finset Filter


/-- Truncation of an arithmetic function to `n ≤ U`. -/
private def core_trunc (f : ArithmeticFunction ℝ) (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then f n else 0, by simp⟩

private theorem core_trunc_apply (f : ArithmeticFunction ℝ) (U n : ℕ) :
    core_trunc f U n = if n ≤ U then f n else 0 := rfl

/-- Möbius as a real arithmetic function. -/
private abbrev core_mu : ArithmeticFunction ℝ :=
  ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ)

/-- Zeta as a real arithmetic function. -/
private abbrev core_zeta : ArithmeticFunction ℝ :=
  ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℝ)

private theorem core_vaughan (U : ℕ) :
    ArithmeticFunction.vonMangoldt =
      core_trunc ArithmeticFunction.vonMangoldt U + core_trunc core_mu U * ArithmeticFunction.log
      - core_trunc ArithmeticFunction.vonMangoldt U * core_trunc core_mu U * core_zeta
      + (core_mu - core_trunc core_mu U) *
          ((ArithmeticFunction.vonMangoldt - core_trunc ArithmeticFunction.vonMangoldt U) *
            core_zeta) := by
  have h1 : ArithmeticFunction.vonMangoldt * core_zeta = ArithmeticFunction.log :=
    ArithmeticFunction.vonMangoldt_mul_zeta
  have h2 : core_mu * core_zeta = 1 := ArithmeticFunction.coe_moebius_mul_coe_zeta
  linear_combination (core_trunc core_mu U) * h1 +
    (core_trunc ArithmeticFunction.vonMangoldt U - ArithmeticFunction.vonMangoldt) * h2

private theorem core_conv_sum (f g : ArithmeticFunction ℝ) (Φ : ℕ → ℂ) (N : ℕ)
    (hΦ : ∀ n, N < n → Φ n = 0) :
    ∑ n ∈ Icc 1 N, ((f * g) n : ℂ) * Φ n
      = ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, (f a : ℂ) * (g b : ℂ) * Φ (a * b) := by
  have hset : ∀ n ∈ Icc 1 N, n.divisorsAntidiagonal =
      (Icc 1 N ×ˢ Icc 1 N).filter (fun p : ℕ × ℕ => p.1 * p.2 = n) := by
    intro n hn
    rw [mem_Icc] at hn
    ext ⟨a, b⟩
    simp only [Nat.mem_divisorsAntidiagonal, mem_filter, mem_product, mem_Icc]
    constructor
    · rintro ⟨rfl, h⟩
      have ha : 0 < a := Nat.pos_of_ne_zero (left_ne_zero_of_mul h)
      have hb : 0 < b := Nat.pos_of_ne_zero (right_ne_zero_of_mul h)
      exact ⟨⟨⟨ha, le_trans (Nat.le_mul_of_pos_right a hb) hn.2⟩,
        ⟨hb, le_trans (Nat.le_mul_of_pos_left b ha) hn.2⟩⟩, rfl⟩
    · rintro ⟨-, rfl⟩
      exact ⟨rfl, by omega⟩
  calc ∑ n ∈ Icc 1 N, ((f * g) n : ℂ) * Φ n
      = ∑ n ∈ Icc 1 N, ∑ p ∈ Icc 1 N ×ˢ Icc 1 N,
          if p.1 * p.2 = n then (f p.1 : ℂ) * (g p.2 : ℂ) * Φ n else 0 := by
        refine sum_congr rfl fun n hn => ?_
        rw [ArithmeticFunction.mul_apply, hset n hn, sum_filter]
        push_cast
        rw [sum_mul]
        refine sum_congr rfl fun p _ => ?_
        split_ifs <;> simp
    _ = ∑ p ∈ Icc 1 N ×ˢ Icc 1 N, ∑ n ∈ Icc 1 N,
          if p.1 * p.2 = n then (f p.1 : ℂ) * (g p.2 : ℂ) * Φ n else 0 := sum_comm
    _ = ∑ p ∈ Icc 1 N ×ˢ Icc 1 N, (f p.1 : ℂ) * (g p.2 : ℂ) * Φ (p.1 * p.2) := by
        refine sum_congr rfl fun p hp => ?_
        rw [sum_ite_eq]
        split_ifs with h
        · rfl
        · rw [mem_product, mem_Icc, mem_Icc] at hp
          rw [mem_Icc, not_and_or] at h
          have : N < p.1 * p.2 := by
            rcases h with h | h
            · exact absurd (Nat.mul_le_mul hp.1.1 hp.2.1) (by simpa using h)
            · omega
          rw [hΦ _ this, mul_zero]
    _ = _ := sum_product _ _ _

private theorem core_card_primChars_le (m : ℕ) [NeZero m] : (primChars m).card ≤ m.totient := by
  classical
  have : NeZero (Monoid.exponent (ZMod m)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  unfold primChars
  refine (card_filter_le _ _).trans ?_
  rw [card_univ, ← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]

/-- The Riesz weight `max (1 - n/x) 0`. -/
private def core_W (x : ℝ) (n : ℕ) : ℝ := max (1 - (n : ℝ) / x) 0

/-- Weighted twisted sum of an arithmetic function over `1 ≤ n ≤ x`. -/
private def core_T (x : ℝ) {m : ℕ} (χ : DirichletCharacter ℂ m) (f : ArithmeticFunction ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, (f n : ℂ) * (χ n * (core_W x n : ℂ))

private theorem core_W_eq_zero {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : ⌊x⌋₊ < n) : core_W x n = 0 := by
  have h1 : x < n := by
    have := Nat.lt_floor_add_one x
    have h2 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2
    linarith
  unfold core_W
  rw [max_eq_right]
  rw [sub_nonpos, le_div_iff₀ hx]
  linarith

private theorem core_W_nonneg (x : ℝ) (n : ℕ) : 0 ≤ core_W x n := le_max_right _ _

private theorem core_W_le_one {x : ℝ} (hx : 0 < x) (n : ℕ) : core_W x n ≤ 1 := by
  unfold core_W
  refine max_le ?_ zero_le_one
  have : 0 ≤ (n : ℝ) / x := by positivity
  linarith

private theorem core_T_add (x : ℝ) {m : ℕ} (χ : DirichletCharacter ℂ m) (f g : ArithmeticFunction
    ℝ) :
    core_T x χ (f + g) = core_T x χ f + core_T x χ g := by
  unfold core_T
  rw [← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [add_apply]
  push_cast
  ring

private theorem core_T_sub (x : ℝ) {m : ℕ} (χ : DirichletCharacter ℂ m) (f g : ArithmeticFunction
    ℝ) :
    core_T x χ (f - g) = core_T x χ f - core_T x χ g := by
  unfold core_T
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [sub_apply]
  push_cast
  ring

private theorem core_sum_range_succ_eq (f : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ range (N + 1), f n = f 0 + ∑ n ∈ Icc 1 N, f n := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
  rfl

private theorem core_psiw_eq {x : ℝ} (hx : 0 < x) {m : ℕ} (χ : DirichletCharacter ℂ m) :
    psiw x χ = core_T x χ ArithmeticFunction.vonMangoldt := by
  unfold psiw core_T
  rw [core_sum_range_succ_eq]
  simp only [ArithmeticFunction.map_zero, Complex.ofReal_zero, zero_mul, zero_add]
  refine sum_congr rfl fun n hn => ?_
  have hn' : (n : ℝ) ≤ x := by
    have := (mem_Icc.1 hn).2
    exact (Nat.cast_le.2 this).trans (Nat.floor_le hx.le)
  have : core_W x n = 1 - (n : ℝ) / x := by
    unfold core_W
    rw [max_eq_left]
    rw [sub_nonneg, div_le_one hx]
    exact hn'
  rw [this]
  ring

private theorem core_T_conv {x : ℝ} (hx : 0 < x) {m : ℕ} (χ : DirichletCharacter ℂ m)
    (f g : ArithmeticFunction ℝ) :
    core_T x χ (f * g) = ∑ a ∈ Icc 1 ⌊x⌋₊, ∑ b ∈ Icc 1 ⌊x⌋₊,
      (f a : ℂ) * (g b : ℂ) * (χ a * χ b * ((max (1 - ((a : ℝ) * b) / x) 0 : ℝ) : ℂ)) := by
  unfold core_T
  rw [core_conv_sum f g (fun n => χ n * (core_W x n : ℂ)) ⌊x⌋₊
    (fun n hn => by rw [core_W_eq_zero hx hn]; simp)]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  unfold core_W
  push_cast
  rw [map_mul]

/-- The Vaughan decomposition of `psiw`. -/
private theorem core_psiw_decomp {x : ℝ} (hx : 0 < x) {m : ℕ} (χ : DirichletCharacter ℂ m) (U : ℕ) :
    psiw x χ = core_T x χ (core_trunc ArithmeticFunction.vonMangoldt U)
      + core_T x χ (core_trunc core_mu U * ArithmeticFunction.log)
      - core_T x χ (core_trunc ArithmeticFunction.vonMangoldt U * core_trunc core_mu U * core_zeta)
      + core_T x χ ((core_mu - core_trunc core_mu U) *
          ((ArithmeticFunction.vonMangoldt - core_trunc ArithmeticFunction.vonMangoldt U) *
            core_zeta)) := by
  rw [core_psiw_eq hx, ← core_T_add, ← core_T_sub, ← core_T_add, ← core_vaughan]

private theorem core_norm_T_le {x : ℝ} (hx : 0 < x) {m : ℕ} (χ : DirichletCharacter ℂ m)
    (f : ArithmeticFunction ℝ) :
    ‖core_T x χ f‖ ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, |f n| := by
  unfold core_T
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (core_W_nonneg x n)]
  have h1 : ‖χ n‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
  have h2 := core_W_le_one hx n
  have h3 := core_W_nonneg x n
  have h4 : ‖χ n‖ * core_W x n ≤ 1 := by
    calc ‖χ n‖ * core_W x n ≤ 1 * 1 := mul_le_mul h1 h2 h3 zero_le_one
      _ = 1 := by ring
  calc |f n| * (‖χ n‖ * core_W x n) ≤ |f n| * 1 := mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
    _ = |f n| := mul_one _

private theorem core_sum_abs_le (g : ℕ → ℝ) (B : ℝ) (M N : ℕ) (hB : 0 ≤ B)
    (h1 : ∀ a ∈ Icc 1 N, |g a| ≤ B) (h2 : ∀ a, M < a → g a = 0) :
    ∑ a ∈ Icc 1 N, |g a| ≤ B * M := by
  calc ∑ a ∈ Icc 1 N, |g a| = ∑ a ∈ (Icc 1 N).filter (· ≤ M), |g a| := by
        rw [sum_filter]
        refine sum_congr rfl fun a _ => ?_
        split_ifs with h
        · rfl
        · rw [h2 a (by omega), abs_zero]
    _ ≤ ∑ a ∈ (Icc 1 N).filter (· ≤ M), B := sum_le_sum fun a ha => h1 a (mem_filter.1 ha).1
    _ = ((Icc 1 N).filter (· ≤ M)).card * B := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (M : ℝ) * B := by
        refine mul_le_mul_of_nonneg_right ?_ hB
        have : ((Icc 1 N).filter (· ≤ M)) ⊆ Icc 1 M := by
          intro a ha
          rw [mem_filter, mem_Icc] at ha
          rw [mem_Icc]
          omega
        have h3 := card_le_card this
        rw [Nat.card_Icc] at h3
        exact_mod_cast h3.trans (by omega)
    _ = B * M := mul_comm _ _

/-! ### Abel summation -/

private theorem core_abel_id (c : ℕ → ℂ) (φ : ℕ → ℝ) (n : ℕ) :
    ∑ b ∈ range (n + 1), c b * (φ b : ℂ) = (∑ b ∈ range (n + 1), c b) * (φ n : ℂ)
      - ∑ b ∈ range n, (∑ i ∈ range (b + 1), c i) * ((φ (b + 1) - φ b : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ (fun b => c b * (φ b : ℂ)) (n + 1), ih,
      sum_range_succ (fun b => (∑ i ∈ range (b + 1), c i) * ((φ (b + 1) - φ b : ℝ) : ℂ)) n,
      sum_range_succ (fun b => c b) (n + 1)]
    push_cast
    ring

private theorem core_abel (c : ℕ → ℂ) (φ : ℕ → ℝ) (P : ℝ) (hP : ∀ t, ‖∑ b ∈ range t, c b‖ ≤ P)
    (n : ℕ) :
    ‖∑ b ∈ range (n + 1), c b * (φ b : ℂ)‖
      ≤ P * (|φ n| + ∑ b ∈ range n, |φ (b + 1) - φ b|) := by
  rw [core_abel_id]
  refine (norm_sub_le _ _).trans ?_
  rw [mul_add, mul_sum]
  refine add_le_add ?_ ?_
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hP _) (abs_nonneg _)
  · refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hP _) (abs_nonneg _)

private theorem core_var (h v : ℕ → ℝ) (H : ℝ) (n : ℕ) (hh : Monotone h) (hv : Antitone v)
    (h0 : 0 ≤ h 0) (hH : h n ≤ H) (hv0 : v 0 ≤ 1) (hvn : 0 ≤ v n) :
    |h n * v n| + ∑ b ∈ range n, |h (b + 1) * v (b + 1) - h b * v b| ≤ 3 * H := by
  have hpt : ∀ b ∈ range n, |h (b + 1) * v (b + 1) - h b * v b|
      ≤ (h (b + 1) - h b) + H * (v b - v (b + 1)) := by
    intro b hb
    rw [mem_range] at hb
    have hv1 : 0 ≤ v (b + 1) := le_trans hvn (hv (by omega))
    have hv2 : v (b + 1) ≤ 1 := le_trans (hv (by omega)) hv0
    have hhb0 : 0 ≤ h b := le_trans h0 (hh (Nat.zero_le _))
    have hhbH : h b ≤ H := le_trans (hh (by omega)) hH
    have hd1 : 0 ≤ h (b + 1) - h b := sub_nonneg.2 (hh (Nat.le_succ b))
    have hd2 : 0 ≤ v b - v (b + 1) := sub_nonneg.2 (hv (Nat.le_succ b))
    have e1 : 0 ≤ (h (b + 1) - h b) * v (b + 1) := mul_nonneg hd1 hv1
    have e1' : (h (b + 1) - h b) * v (b + 1) ≤ h (b + 1) - h b := mul_le_of_le_one_right hd1 hv2
    have e2 : 0 ≤ h b * (v b - v (b + 1)) := mul_nonneg hhb0 hd2
    have e2' : h b * (v b - v (b + 1)) ≤ H * (v b - v (b + 1)) :=
      mul_le_mul_of_nonneg_right hhbH hd2
    have heq : h (b + 1) * v (b + 1) - h b * v b
        = (h (b + 1) - h b) * v (b + 1) - h b * (v b - v (b + 1)) := by ring
    rw [heq, abs_le]
    constructor <;> linarith
  have hs1 : ∑ b ∈ range n, (h (b + 1) - h b) = h n - h 0 := sum_range_sub h n
  have hs2 : ∑ b ∈ range n, (v b - v (b + 1)) = v 0 - v n := sum_range_sub' v n
  have hsum := sum_le_sum hpt
  rw [sum_add_distrib, ← mul_sum, hs1, hs2] at hsum
  have hvn1 : v n ≤ 1 := le_trans (hv (Nat.zero_le n)) hv0
  have hhn : 0 ≤ h n := le_trans h0 (hh (Nat.zero_le n))
  have hA : |h n * v n| ≤ H := by
    rw [abs_of_nonneg (mul_nonneg hhn hvn)]
    calc h n * v n ≤ h n * 1 := mul_le_mul_of_nonneg_left hvn1 hhn
      _ ≤ H := by linarith
  have hH0 : 0 ≤ H := le_trans hhn hH
  have : H * (v 0 - v n) ≤ H * 1 := mul_le_mul_of_nonneg_left (by linarith) hH0
  linarith

private theorem core_typeI {m : ℕ} (hm : 2 ≤ m) (χ : DirichletCharacter ℂ m) (hχ : χ.IsPrimitive)
    {x : ℝ} (hx : 1 ≤ x) (g h : ArithmeticFunction ℝ) (hmono : Monotone (fun n => h n))
    (hh0 : ∀ n, 0 ≤ h n) (hhH : ∀ n ≤ ⌊x⌋₊, h n ≤ 1 + Real.log x) :
    ‖core_T x χ (g * h)‖ ≤ (∑ a ∈ Icc 1 ⌊x⌋₊, |g a|) *
      (3 * (1 + Real.log x) * (2 * √(m : ℝ) * (1 + Real.log m))) := by
  have hx0 : 0 < x := by linarith
  have hχ0 : χ ((0 : ℕ) : ZMod m) = 0 := by
    have : Fact (1 < m) := ⟨by omega⟩
    rw [Nat.cast_zero]
    exact MulChar.map_zero χ
  have hP0 : 0 ≤ 2 * √(m : ℝ) * (1 + Real.log m) := by
    have : 0 ≤ Real.log m := Real.log_natCast_nonneg m
    positivity
  rw [core_T_conv hx0, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  set v : ℕ → ℝ := fun b => max (1 - ((a : ℝ) * b) / x) 0 with hv
  have hfac : ∑ b ∈ Icc 1 ⌊x⌋₊, (g a : ℂ) * (h b : ℂ) *
        (χ a * χ b * ((max (1 - ((a : ℝ) * b) / x) 0 : ℝ) : ℂ))
      = ((g a : ℂ) * χ a) * ∑ b ∈ range (⌊x⌋₊ + 1), χ b * ((h b * v b : ℝ) : ℂ) := by
    rw [core_sum_range_succ_eq, hχ0, zero_mul, zero_add, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    simp only [hv]
    push_cast
    ring
  rw [hfac, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hvanti : Antitone v := by
    intro b b' hbb'
    simp only [hv]
    have hb : (b : ℝ) ≤ b' := by exact_mod_cast hbb'
    have : (a : ℝ) * b ≤ a * b' := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg a)
    have : (a : ℝ) * b / x ≤ a * b' / x := div_le_div_of_nonneg_right this hx0.le
    exact max_le_max (by linarith) le_rfl
  have hv0 : v 0 ≤ 1 := by simp [hv]
  have hvn : 0 ≤ v ⌊x⌋₊ := le_max_right _ _
  have hI : ‖∑ b ∈ range (⌊x⌋₊ + 1), χ b * ((h b * v b : ℝ) : ℂ)‖
      ≤ (2 * √(m : ℝ) * (1 + Real.log m)) * (3 * (1 + Real.log x)) := by
    refine (core_abel (fun b => χ b) (fun b => h b * v b) _ (polya_vinogradov hm χ hχ)
      ⌊x⌋₊).trans ?_
    exact mul_le_mul_of_nonneg_left
      (core_var (fun n => h n) v _ ⌊x⌋₊ hmono hvanti (hh0 0) (hhH _ le_rfl) hv0 hvn) hP0
  have hχa : ‖χ a‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
  calc |g a| * ‖χ a‖ * ‖∑ b ∈ range (⌊x⌋₊ + 1), χ b * ((h b * v b : ℝ) : ℂ)‖
      ≤ |g a| * 1 * ((2 * √(m : ℝ) * (1 + Real.log m)) * (3 * (1 + Real.log x))) := by
        gcongr
    _ = |g a| * (3 * (1 + Real.log x) * (2 * √(m : ℝ) * (1 + Real.log m))) := by ring

private theorem core_trunc_zero (f : ArithmeticFunction ℝ) {U n : ℕ} (h : U < n) :
    core_trunc f U n = 0 := by
  rw [core_trunc_apply]
  split_ifs with h'
  · omega
  · rfl

private theorem core_log_mono : Monotone (fun n => ArithmeticFunction.log n) := by
  intro a b hab
  simp only [ArithmeticFunction.log_apply]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using Real.log_natCast_nonneg b
  · exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hab)

private theorem core_log_nonneg (n : ℕ) : 0 ≤ ArithmeticFunction.log n := by
  rw [ArithmeticFunction.log_apply]
  exact Real.log_natCast_nonneg n

private theorem core_log_le {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : n ≤ ⌊x⌋₊) :
    Real.log n ≤ Real.log x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simpa using Real.log_nonneg hx
  · exact Real.log_le_log (by exact_mod_cast hn0)
      ((Nat.cast_le.2 hn).trans (Nat.floor_le (by linarith)))

private theorem core_zeta_apply (n : ℕ) : core_zeta n = if n = 0 then 0 else 1 := by
  simp [core_zeta, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]

private theorem core_zeta_mono : Monotone (fun n => core_zeta n) := by
  intro a b hab
  simp only [core_zeta_apply]
  split_ifs <;> first | (exfalso; omega) | norm_num

private theorem core_mu_abs (n : ℕ) : |core_mu n| ≤ 1 := by
  simp only [core_mu, ArithmeticFunction.intCoe_apply]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

private theorem core_G_abs (U n : ℕ) : |core_trunc core_mu U n| ≤ 1 := by
  rw [core_trunc_apply]
  split_ifs
  · exact core_mu_abs n
  · simp

private theorem core_F_abs (U n : ℕ) : |core_trunc ArithmeticFunction.vonMangoldt U n| ≤ Real.log
    n := by
  rw [core_trunc_apply]
  split_ifs
  · rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact ArithmeticFunction.vonMangoldt_le_log
  · simpa using Real.log_natCast_nonneg n

private theorem core_FG_abs (U t : ℕ) :
    |(core_trunc ArithmeticFunction.vonMangoldt U * core_trunc core_mu U) t| ≤ Real.log t := by
  rw [ArithmeticFunction.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ p ∈ t.divisorsAntidiagonal,
        |core_trunc ArithmeticFunction.vonMangoldt U p.1 * core_trunc core_mu U p.2|
      ≤ ∑ p ∈ t.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt p.1 := by
        refine sum_le_sum fun p _ => ?_
        rw [abs_mul]
        have h1 : |core_trunc ArithmeticFunction.vonMangoldt U p.1|
            ≤ ArithmeticFunction.vonMangoldt p.1 := by
          rw [core_trunc_apply]
          split_ifs
          · rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          · simp
        calc _ ≤ ArithmeticFunction.vonMangoldt p.1 * 1 :=
              mul_le_mul h1 (core_G_abs U p.2) (abs_nonneg _)
                ArithmeticFunction.vonMangoldt_nonneg
          _ = _ := mul_one _
    _ = Real.log t := by
        rw [Nat.sum_divisorsAntidiagonal (fun a _ => ArithmeticFunction.vonMangoldt a)]
        exact ArithmeticFunction.vonMangoldt_sum

private theorem core_FG_zero (U t : ℕ) (ht : U ^ 2 < t) :
    (core_trunc ArithmeticFunction.vonMangoldt U * core_trunc core_mu U) t = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun p hp => ?_
  rw [Nat.mem_divisorsAntidiagonal] at hp
  rw [core_trunc_apply, core_trunc_apply]
  split_ifs with h1 h2
  · exfalso
    have : p.1 * p.2 ≤ U * U := Nat.mul_le_mul h1 h2
    rw [hp.1] at this
    nlinarith
  · simp
  · simp
  · simp

/-- Bound for the three type I pieces. -/
private theorem core_typeI_all {m : ℕ} (hm : 2 ≤ m) (χ : DirichletCharacter ℂ m) (hχ :
    χ.IsPrimitive)
    {x : ℝ} (hx : 1 ≤ x) (U : ℕ) :
    ‖core_T x χ (core_trunc ArithmeticFunction.vonMangoldt U)‖
      + ‖core_T x χ (core_trunc core_mu U * ArithmeticFunction.log)‖
      + ‖core_T x χ (core_trunc ArithmeticFunction.vonMangoldt U * core_trunc core_mu U *
          core_zeta)‖
      ≤ Real.log x * U + (U + Real.log x * U ^ 2) *
          (3 * (1 + Real.log x) * (2 * √(m : ℝ) * (1 + Real.log m))) := by
  have hx0 : 0 < x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : ‖core_T x χ (core_trunc ArithmeticFunction.vonMangoldt U)‖ ≤ Real.log x * U := by
    refine (core_norm_T_le hx0 χ _).trans ?_
    refine core_sum_abs_le _ _ U _ hl (fun a ha => ?_) (fun a ha => ?_)
    · exact (core_F_abs U a).trans (core_log_le hx (mem_Icc.1 ha).2)
    · exact core_trunc_zero _ (by omega)
  have h2 : ‖core_T x χ (core_trunc core_mu U * ArithmeticFunction.log)‖
      ≤ U * (3 * (1 + Real.log x) * (2 * √(m : ℝ) * (1 + Real.log m))) := by
    refine (core_typeI hm χ hχ hx _ _ core_log_mono core_log_nonneg ?_).trans ?_
    · intro n hn
      rw [ArithmeticFunction.log_apply]
      linarith [core_log_le hx hn]
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := core_sum_abs_le (fun a => core_trunc core_mu U a) 1 U ⌊x⌋₊ zero_le_one
        (fun a _ => core_G_abs U a) (fun a ha => by exact core_trunc_zero _ (by omega))
      simpa using this
  have h3 : ‖core_T x χ (core_trunc ArithmeticFunction.vonMangoldt U * core_trunc core_mu U *
          core_zeta)‖
      ≤ (Real.log x * U ^ 2) * (3 * (1 + Real.log x) * (2 * √(m : ℝ) * (1 + Real.log m))) := by
    refine (core_typeI hm χ hχ hx _ _ core_zeta_mono ?_ ?_).trans ?_
    · intro n
      rw [core_zeta_apply]
      split_ifs <;> norm_num
    · intro n _
      rw [core_zeta_apply]
      split_ifs <;> linarith
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := core_sum_abs_le (fun a => (core_trunc ArithmeticFunction.vonMangoldt U *
          core_trunc core_mu U) a) (Real.log x) (U ^ 2) ⌊x⌋₊ hl
        (fun a ha => (core_FG_abs U a).trans (core_log_le hx (mem_Icc.1 ha).2))
        (fun a ha => core_FG_zero U a ha)
      simpa using this
  have := add_le_add (add_le_add h1 h2) h3
  linarith

/-- Type II coefficient `μ · 1_{> U}`. -/
private def core_alpha (U : ℕ) : ArithmeticFunction ℝ := core_mu - core_trunc core_mu U

/-- Type II coefficient `(Λ · 1_{> U}) * 1`. -/
private def core_beta (U : ℕ) : ArithmeticFunction ℝ :=
  (ArithmeticFunction.vonMangoldt - core_trunc ArithmeticFunction.vonMangoldt U) * core_zeta

private theorem core_alpha_zero {U l : ℕ} (h : l ≤ U) : core_alpha U l = 0 := by
  simp [core_alpha, sub_apply, core_trunc_apply, h]

private theorem core_alpha_abs (U l : ℕ) : |core_alpha U l| ≤ 1 := by
  unfold core_alpha
  rw [sub_apply, core_trunc_apply]
  split_ifs
  · simp
  · simpa using core_mu_abs l

private theorem core_beta_apply (U c : ℕ) : core_beta U c =
    ∑ i ∈ c.divisors, (if i ≤ U then 0 else ArithmeticFunction.vonMangoldt i) := by
  unfold core_beta
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [sub_apply, core_trunc_apply]
  split_ifs <;> ring

private theorem core_beta_zero {U c : ℕ} (h : c ≤ U) : core_beta U c = 0 := by
  rw [core_beta_apply]
  refine sum_eq_zero fun i hi => ?_
  have : i ≤ c := Nat.divisor_le hi
  rw [ite_eq_left (by omega)]

private theorem core_beta_nonneg (U c : ℕ) : 0 ≤ core_beta U c := by
  rw [core_beta_apply]
  refine sum_nonneg fun i _ => ?_
  split_ifs
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

private theorem core_beta_le (U c : ℕ) : core_beta U c ≤ Real.log c := by
  rw [core_beta_apply, ← ArithmeticFunction.vonMangoldt_sum]
  refine sum_le_sum fun i _ => ?_
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

/-- The dyadic block sums of the type II part. -/
private def core_B (x : ℝ) {m : ℕ} (χ : DirichletCharacter ℂ m) (U j : ℕ) : ℂ :=
  ∑ l ∈ Ioc (U * 2 ^ j) (U * 2 ^ (j + 1)), ∑ c ∈ Ioc U ⌊x / ((U * 2 ^ j : ℕ) : ℝ)⌋₊,
    (core_alpha U l : ℂ) * (core_beta U c : ℂ) * χ l * χ c *
      ((max (1 - ((l : ℝ) * c) / x) 0 : ℝ) : ℂ)

private theorem core_dyadic (f : ℕ → ℂ) (U J : ℕ) :
    ∑ l ∈ Ioc U (U * 2 ^ J), f l
      = ∑ j ∈ range J, ∑ l ∈ Ioc (U * 2 ^ j) (U * 2 ^ (j + 1)), f l := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, ← ih, sum_Ioc_consecutive _
      (Nat.le_mul_of_pos_right U (pow_pos two_pos J))
      (Nat.mul_le_mul_left U (Nat.pow_le_pow_right two_pos (Nat.le_succ J)))]

private theorem core_regroup {x : ℝ} (hx : 0 < x) (U J : ℕ) (hU : 1 ≤ U) (hJ : ⌊x⌋₊ ≤ U * 2 ^ J)
    (Ψ : ℕ → ℕ → ℂ) (hα : ∀ l c, l ≤ U → Ψ l c = 0) (hβ : ∀ l c, c ≤ U → Ψ l c = 0)
    (hW : ∀ l c : ℕ, x < (l : ℝ) * c → Ψ l c = 0) :
    ∑ l ∈ Icc 1 ⌊x⌋₊, ∑ c ∈ Icc 1 ⌊x⌋₊, Ψ l c
      = ∑ j ∈ range J, ∑ l ∈ Ioc (U * 2 ^ j) (U * 2 ^ (j + 1)),
          ∑ c ∈ Ioc U ⌊x / ((U * 2 ^ j : ℕ) : ℝ)⌋₊, Ψ l c := by
  have hxN : ∀ n : ℕ, ⌊x⌋₊ < n → x < n := fun n hn =>
    (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hn)
  have h1 : ∑ l ∈ Ioc U ⌊x⌋₊, ∑ c ∈ Icc 1 ⌊x⌋₊, Ψ l c
      = ∑ l ∈ Icc 1 ⌊x⌋₊, ∑ c ∈ Icc 1 ⌊x⌋₊, Ψ l c := by
    refine sum_subset (fun l hl => ?_) (fun l hl hl' => ?_)
    · rw [mem_Ioc] at hl
      rw [mem_Icc]
      omega
    · rw [mem_Icc] at hl
      rw [mem_Ioc] at hl'
      exact sum_eq_zero fun c _ => hα l c (by omega)
  have h2 : ∑ l ∈ Ioc U ⌊x⌋₊, ∑ c ∈ Icc 1 ⌊x⌋₊, Ψ l c
      = ∑ l ∈ Ioc U (U * 2 ^ J), ∑ c ∈ Icc 1 ⌊x⌋₊, Ψ l c := by
    refine sum_subset (Ioc_subset_Ioc_right hJ) (fun l hl hl' => ?_)
    rw [mem_Ioc] at hl hl'
    have hlN : ⌊x⌋₊ < l := by omega
    refine sum_eq_zero fun c hc => hW l c ?_
    have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (mem_Icc.1 hc).1
    have := hxN l hlN
    nlinarith
  rw [← h1, h2, core_dyadic]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l hl => ?_
  have hL0 : (0 : ℝ) < ((U * 2 ^ j : ℕ) : ℝ) := by
    have : 0 < U * 2 ^ j := Nat.mul_pos (by omega) (pow_pos two_pos j)
    exact_mod_cast this
  refine (sum_subset (fun c hc => ?_) (fun c hc hc' => ?_)).symm
  · rw [mem_Ioc] at hc
    rw [mem_Icc]
    refine ⟨by omega, hc.2.trans (Nat.floor_le_floor ?_)⟩
    exact div_le_self hx.le (by exact_mod_cast hL0)
  · rw [mem_Ioc, not_and_or, not_lt, not_le] at hc'
    rcases hc' with hc' | hc'
    · exact hβ l c hc'
    · refine hW l c ?_
      have h3 : x / ((U * 2 ^ j : ℕ) : ℝ) < c := Nat.lt_of_floor_lt hc'
      have h4 : ((U * 2 ^ j : ℕ) : ℝ) < l := by exact_mod_cast (mem_Ioc.1 hl).1
      have h5 : x = ((U * 2 ^ j : ℕ) : ℝ) * (x / ((U * 2 ^ j : ℕ) : ℝ)) := by
        field_simp
      rw [h5]
      have h6 : 0 < x / ((U * 2 ^ j : ℕ) : ℝ) := div_pos hx hL0
      exact mul_lt_mul'' h4 h3 hL0.le h6.le

/-- The type II part is the sum of the dyadic blocks. -/
private theorem core_typeII_eq {x : ℝ} (hx : 0 < x) {m : ℕ} (χ : DirichletCharacter ℂ m) (U J : ℕ)
    (hU : 1 ≤ U) (hJ : ⌊x⌋₊ ≤ U * 2 ^ J) :
    core_T x χ (core_alpha U * core_beta U) = ∑ j ∈ range J, core_B x χ U j := by
  rw [core_T_conv hx]
  unfold core_B
  have hc : ∀ l c : ℕ, (core_alpha U l : ℂ) * (core_beta U c : ℂ) *
      (χ l * χ c * ((max (1 - ((l : ℝ) * c) / x) 0 : ℝ) : ℂ))
      = (core_alpha U l : ℂ) * (core_beta U c : ℂ) * χ l * χ c *
          ((max (1 - ((l : ℝ) * c) / x) 0 : ℝ) : ℂ) := fun l c => by ring
  simp_rw [hc]
  refine core_regroup hx U J hU hJ _ (fun l c h => ?_) (fun l c h => ?_) (fun l c h => ?_)
  · simp [core_alpha_zero h]
  · simp [core_beta_zero h]
  · have : max (1 - ((l : ℝ) * c) / x) 0 = 0 := by
      rw [max_eq_right]
      rw [sub_nonpos, le_div_iff₀ hx]
      linarith
    simp [this]

private theorem core_sqrt_add_sq_le {a Q : ℝ} (ha : 0 ≤ a) (hQ : 0 ≤ Q) : √(a + Q ^ 2) ≤ √a + Q :=
    by
  rw [Real.sqrt_le_left (by positivity)]
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sqrt_nonneg a
  nlinarith [mul_nonneg h2 hQ]

private theorem core_block_real (ℓ x U L K M Q A B : ℝ) (hℓ : 0 ≤ ℓ) (hx : 0 < x) (hU : 2 ≤ U)
    (hQ : 0 ≤ Q) (hL1 : U / 2 ≤ L) (hL2 : L ≤ x / U) (hK : 0 ≤ K) (hLK : L * K ≤ x)
    (hM : M ≤ x / L) (hA : A ≤ L) (hB : B ≤ K * ℓ ^ 2) :
    10 * ℓ * √(L + Q ^ 2) * √(M + Q ^ 2) * √A * √B
      ≤ 30 * ℓ ^ 2 * (x + Q * x / √U + Q ^ 2 * √x) := by
  have hU0 : 0 < U := by linarith
  have hL0 : 0 < L := by linarith
  have hxL : 0 ≤ x / L := by positivity
  have h1 : √(L + Q ^ 2) ≤ √L + Q := core_sqrt_add_sq_le hL0.le hQ
  have h2 : √(M + Q ^ 2) ≤ √(x / L) + Q :=
    (Real.sqrt_le_sqrt (by linarith)).trans (core_sqrt_add_sq_le hxL hQ)
  have h3 : √A ≤ √L := Real.sqrt_le_sqrt hA
  have h4 : √B ≤ √K * ℓ := by
    calc √B ≤ √(K * ℓ ^ 2) := Real.sqrt_le_sqrt hB
      _ = √K * ℓ := by rw [Real.sqrt_mul hK, Real.sqrt_sq hℓ]
  set p := √L with hp
  set r := √(x / L) with hr
  set k := √K with hk
  set X := √x with hX
  set s := √(x / U) with hs
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hk0 : 0 ≤ k := Real.sqrt_nonneg _
  have hX0 : 0 ≤ X := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have step1 : 10 * ℓ * √(L + Q ^ 2) * √(M + Q ^ 2) * √A * √B
      ≤ 10 * ℓ * (p + Q) * (r + Q) * p * (k * ℓ) := by
    gcongr
  have hpk : p * k ≤ X := by
    rw [hp, hk, hX, ← Real.sqrt_mul hL0.le]
    exact Real.sqrt_le_sqrt hLK
  have hpr : p * r = X := by
    rw [hp, hr, hX, ← Real.sqrt_mul hL0.le]
    congr 1
    field_simp
  have hps : p ≤ s := Real.sqrt_le_sqrt hL2
  have hrs : r ≤ 2 * s := by
    have e1 : x / L ≤ 4 * (x / U) := by
      rw [div_le_iff₀ hL0]
      have : x / U * U = x := by field_simp
      nlinarith [div_nonneg hx.le hU0.le]
    calc r ≤ √(4 * (x / U)) := Real.sqrt_le_sqrt e1
      _ = 2 * s := by
        rw [Real.sqrt_mul (by norm_num), hs]
        congr 1
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsX : s * X = x / √U := by
    rw [hs, hX, Real.sqrt_div' _ hU0.le]
    have := Real.mul_self_sqrt hx.le
    field_simp
    linarith
  have hXX : X * X = x := Real.mul_self_sqrt hx.le
  have key : (p + Q) * (r + Q) * (p * k) ≤ x + 3 * (Q * (x / √U)) + Q ^ 2 * X := by
    have e1 : (p + Q) * (r + Q) * (p * k) ≤ (p + Q) * (r + Q) * X :=
      mul_le_mul_of_nonneg_left hpk (by positivity)
    have e2 : (p + Q) * (r + Q) * X = X * X + Q * p * X + Q * r * X + Q ^ 2 * X := by
      rw [show (p + Q) * (r + Q) = p * r + Q * p + Q * r + Q ^ 2 by ring, hpr]
      ring
    have e3 : Q * p * X ≤ Q * s * X := by gcongr
    have e4 : Q * r * X ≤ Q * (2 * s) * X := by gcongr
    have e5 : Q * s * X = Q * (x / √U) := by rw [mul_assoc, hsX]
    nlinarith
  have hc : 0 ≤ Q * (x / √U) := by positivity
  have hd : 0 ≤ Q ^ 2 * X := by positivity
  have hl2 : 0 ≤ ℓ ^ 2 := by positivity
  calc 10 * ℓ * √(L + Q ^ 2) * √(M + Q ^ 2) * √A * √B
      ≤ 10 * ℓ * (p + Q) * (r + Q) * p * (k * ℓ) := step1
    _ = 10 * ℓ ^ 2 * ((p + Q) * (r + Q) * (p * k)) := by ring
    _ ≤ 10 * ℓ ^ 2 * (x + 3 * (Q * (x / √U)) + Q ^ 2 * X) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ ≤ 30 * ℓ ^ 2 * (x + Q * x / √U + Q ^ 2 * √x) := by
        rw [mul_div_assoc, ← hX]
        nlinarith [mul_nonneg hl2 hx.le, mul_nonneg hl2 hd, mul_nonneg hl2 hc]

private theorem core_block {x : ℝ} (hx : 3 ≤ x) {U' : ℝ} (hU' : 2 ≤ U') (Q j : ℕ) :
    ∑ m ∈ Icc 1 Q, ((m : ℝ) / m.totient) * ∑ χ ∈ primChars m, ‖core_B x χ ⌊U'⌋₊ j‖
      ≤ 30 * Real.log x ^ 2 * (x + Q * x / √U' + (Q : ℝ) ^ 2 * √x) := by
  have hx0 : 0 < x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  set U := ⌊U'⌋₊ with hUdef
  have hUlt : U' < (U : ℝ) + 1 := Nat.lt_floor_add_one U'
  have hUle : (U : ℝ) ≤ U' := Nat.floor_le (by linarith)
  have hU1 : 1 ≤ U := by
    have : (1 : ℝ) < U := by linarith
    exact_mod_cast this.le
  set L := U * 2 ^ j with hLdef
  have hLpos : 0 < L := Nat.mul_pos (by omega) (pow_pos two_pos j)
  have hL0 : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
  set K := ⌊x / (L : ℝ)⌋₊ with hKdef
  have hKle : (K : ℝ) ≤ x / L := Nat.floor_le (div_nonneg hx0.le hL0.le)
  have hKN : K ≤ ⌊x⌋₊ := Nat.floor_le_floor (div_le_self hx0.le (by exact_mod_cast hLpos))
  refine (type_II x (by linarith) Q L (U * 2 ^ (j + 1)) U K
    (fun l => (core_alpha U l : ℂ)) (fun c => (core_beta U c : ℂ))).trans ?_
  have hL10 : ((U * 2 ^ (j + 1) : ℕ) : ℝ) - (L : ℝ) = (L : ℝ) := by
    rw [hLdef]
    push_cast
    ring
  rw [hL10]
  rcases le_or_gt K U with hKU | hKU
  · rw [Ioc_eq_empty (not_lt.2 hKU), sum_empty, Real.sqrt_zero, mul_zero]
    positivity
  have hKU' : (U : ℝ) + 1 ≤ K := by exact_mod_cast hKU
  refine core_block_real _ _ _ _ _ _ _ _ _ hl hx0 hU' (Nat.cast_nonneg Q) ?_ ?_
    (Nat.cast_nonneg K) ?_ ?_ ?_ ?_
  · -- U'/2 ≤ L
    have : (U : ℝ) ≤ L := by
      rw [hLdef]
      push_cast
      have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      nlinarith
    linarith
  · -- L ≤ x / U'
    rw [le_div_iff₀ (by linarith)]
    have h1 : (L : ℝ) * K ≤ x := by
      have := mul_le_mul_of_nonneg_left hKle hL0.le
      rwa [mul_div_cancel₀ _ hL0.ne'] at this
    nlinarith
  · have := mul_le_mul_of_nonneg_left hKle hL0.le
    rwa [mul_div_cancel₀ _ hL0.ne'] at this
  · have : (0 : ℝ) ≤ U := Nat.cast_nonneg U
    linarith
  · -- ∑ ‖a‖² ≤ L
    calc ∑ l ∈ Ioc L (U * 2 ^ (j + 1)), ‖(core_alpha U l : ℂ)‖ ^ 2
        ≤ ∑ l ∈ Ioc L (U * 2 ^ (j + 1)), (1 : ℝ) := by
          refine sum_le_sum fun l _ => ?_
          rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
          have := core_alpha_abs U l
          rw [abs_le] at this
          nlinarith
      _ = (L : ℝ) := by
          rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
          rw [hLdef, pow_succ]
          push_cast [Nat.cast_sub (by nlinarith : U * 2 ^ j ≤ U * (2 ^ j * 2))]
          ring
  · -- ∑ ‖b‖² ≤ K ℓ²
    calc ∑ c ∈ Ioc U K, ‖(core_beta U c : ℂ)‖ ^ 2
        ≤ ∑ c ∈ Ioc U K, Real.log x ^ 2 := by
          refine sum_le_sum fun c hc => ?_
          rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
          have h1 := core_beta_nonneg U c
          have h2 : core_beta U c ≤ Real.log x :=
            (core_beta_le U c).trans (core_log_le (by linarith) ((mem_Ioc.1 hc).2.trans hKN))
          nlinarith
      _ = ((K - U : ℕ) : ℝ) * Real.log x ^ 2 := by rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]
      _ ≤ (K : ℝ) * Real.log x ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Nat.sub_le K U

private theorem core_one_le_log {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

private theorem core_J_bound {x : ℝ} (hx : 3 ≤ x) :
    ((Nat.log 2 ⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ 3 * Real.log x := by
  have hl := core_one_le_log hx
  have hN : ⌊x⌋₊ ≠ 0 := by
    have : (1 : ℝ) ≤ ⌊x⌋₊ := by
      have := Nat.lt_floor_add_one x
      have h2 : (3 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
      linarith
    intro h
    rw [h] at this
    norm_num at this
  have h1 : ((2 : ℕ) ^ Nat.log 2 ⌊x⌋₊ : ℕ) ≤ ⌊x⌋₊ := Nat.pow_log_le_self 2 hN
  have h2 : (2 : ℝ) ^ Nat.log 2 ⌊x⌋₊ ≤ x := by
    have : ((2 ^ Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast h1
    push_cast at this
    exact this.trans (Nat.floor_le (by linarith))
  have h3 : (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log 2 ≤ Real.log x := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h2
  have h4 := Real.log_two_gt_d9
  have h5 : (Nat.log 2 ⌊x⌋₊ : ℝ) ≤ 2 * Real.log x := by
    have h6 : (0 : ℝ) ≤ Nat.log 2 ⌊x⌋₊ := Nat.cast_nonneg _
    nlinarith
  push_cast
  linarith

private theorem core_J_cover (x : ℝ) {U : ℕ} (hU : 1 ≤ U) :
    ⌊x⌋₊ ≤ U * 2 ^ (Nat.log 2 ⌊x⌋₊ + 1) := by
  have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊x⌋₊
  calc ⌊x⌋₊ ≤ 2 ^ (Nat.log 2 ⌊x⌋₊ + 1) := this.le
    _ ≤ U * 2 ^ (Nat.log 2 ⌊x⌋₊ + 1) := Nat.le_mul_of_pos_left _ (by omega)

private theorem core_psiw_trivial {x : ℝ} (hx : 1 ≤ x) {m : ℕ} (χ : DirichletCharacter ℂ m) :
    ‖psiw x χ‖ ≤ x * Real.log x := by
  have hx0 : 0 < x := by linarith
  rw [core_psiw_eq hx0]
  refine (core_norm_T_le hx0 χ _).trans ?_
  calc ∑ n ∈ Icc 1 ⌊x⌋₊, |ArithmeticFunction.vonMangoldt n|
      ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, Real.log x := by
        refine sum_le_sum fun n hn => ?_
        rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact ArithmeticFunction.vonMangoldt_le_log.trans (core_log_le hx (mem_Icc.1 hn).2)
    _ = ⌊x⌋₊ * Real.log x := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
    _ ≤ x * Real.log x :=
        mul_le_mul_of_nonneg_right (Nat.floor_le hx0.le) (Real.log_nonneg hx)

private theorem core_norm4 (A B C D : ℂ) : ‖A + B - C + D‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ := by
  have h1 := norm_add_le (A + B - C) D
  have h2 := norm_sub_le (A + B) C
  have h3 := norm_add_le A B
  linarith

private theorem core_pointwise {m : ℕ} (hm : 2 ≤ m) (χ : DirichletCharacter ℂ m) (hχ :
    χ.IsPrimitive)
    {x : ℝ} (hx : 3 ≤ x) {U' : ℝ} (hU' : 2 ≤ U') :
    ‖psiw x χ‖ ≤ (Real.log x * ⌊U'⌋₊ + (⌊U'⌋₊ + Real.log x * (⌊U'⌋₊ : ℝ) ^ 2) *
          (3 * (1 + Real.log x) * (2 * √(m : ℝ) * (1 + Real.log m))))
        + ∑ j ∈ range (Nat.log 2 ⌊x⌋₊ + 1), ‖core_B x χ ⌊U'⌋₊ j‖ := by
  have hx0 : 0 < x := by linarith
  have hU1 : 1 ≤ ⌊U'⌋₊ := Nat.le_floor (by norm_num; linarith)
  rw [core_psiw_decomp hx0 χ ⌊U'⌋₊]
  have h4 : core_T x χ ((core_mu - core_trunc core_mu ⌊U'⌋₊) *
      ((ArithmeticFunction.vonMangoldt - core_trunc ArithmeticFunction.vonMangoldt ⌊U'⌋₊) *
        core_zeta)) = ∑ j ∈ range (Nat.log 2 ⌊x⌋₊ + 1), core_B x χ ⌊U'⌋₊ j :=
    core_typeII_eq hx0 χ ⌊U'⌋₊ _ hU1 (core_J_cover x hU1)
  rw [h4]
  have hI := core_typeI_all hm χ hχ (by linarith : (1 : ℝ) ≤ x) ⌊U'⌋₊
  have hB := norm_sum_le (range (Nat.log 2 ⌊x⌋₊ + 1)) (fun j => core_B x χ ⌊U'⌋₊ j)
  refine (core_norm4 _ _ _ _).trans ?_
  linarith

private theorem core_E_bound {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 3 ≤ x) (hmx : (m : ℝ) ≤ x)
    {U' : ℝ} (hU' : 2 ≤ U') :
    Real.log x * ⌊U'⌋₊ + (⌊U'⌋₊ + Real.log x * (⌊U'⌋₊ : ℝ) ^ 2) *
          (3 * (1 + Real.log x) * (2 * √(m : ℝ) * (1 + Real.log m)))
      ≤ 49 * Real.log x ^ 3 * U' ^ 2 * √(m : ℝ) := by
  have hl := core_one_le_log hx
  set ℓ := Real.log x
  have hu0 : (0 : ℝ) ≤ ⌊U'⌋₊ := Nat.cast_nonneg _
  have hu : (⌊U'⌋₊ : ℝ) ≤ U' := Nat.floor_le (by linarith)
  set u : ℝ := (⌊U'⌋₊ : ℝ)
  have hsm : 1 ≤ √(m : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hm
  have hlm0 : 0 ≤ Real.log m := Real.log_natCast_nonneg m
  have hlm : Real.log m ≤ ℓ := Real.log_le_log (by exact_mod_cast hm) hmx
  have hu2 : u ^ 2 ≤ U' ^ 2 := pow_le_pow_left₀ hu0 hu 2
  have huU : u ≤ U' ^ 2 := by nlinarith
  have a1 : u + ℓ * u ^ 2 ≤ 2 * ℓ * U' ^ 2 := by nlinarith
  have a2 : 3 * (1 + ℓ) ≤ 6 * ℓ := by linarith
  have a3 : 2 * √(m : ℝ) * (1 + Real.log m) ≤ 4 * ℓ * √(m : ℝ) := by nlinarith
  have hprod : (u + ℓ * u ^ 2) * (3 * (1 + ℓ) * (2 * √(m : ℝ) * (1 + Real.log m)))
      ≤ (2 * ℓ * U' ^ 2) * (6 * ℓ * (4 * ℓ * √(m : ℝ))) :=
    mul_le_mul a1 (mul_le_mul a2 a3 (by positivity) (by positivity)) (by positivity)
      (by positivity)
  have hfirst : ℓ * u ≤ ℓ ^ 3 * U' ^ 2 * √(m : ℝ) := by
    have e1 : ℓ * u ≤ ℓ * U' ^ 2 := mul_le_mul_of_nonneg_left huU (by linarith)
    have e2 : ℓ ≤ ℓ ^ 3 := le_self_pow₀ hl (by norm_num)
    have e3 : ℓ * U' ^ 2 ≤ ℓ ^ 3 * U' ^ 2 := mul_le_mul_of_nonneg_right e2 (by positivity)
    have e4 : ℓ ^ 3 * U' ^ 2 ≤ ℓ ^ 3 * U' ^ 2 * √(m : ℝ) :=
      le_mul_of_one_le_right (by positivity) hsm
    linarith
  nlinarith

private theorem core_isPrimitive_of_mem {m : ℕ} {χ : DirichletCharacter ℂ m} (h : χ ∈ primChars m) :
    χ.IsPrimitive := by
  classical
  unfold primChars at h
  exact (mem_filter.1 h).2

private theorem core_term_bound {x : ℝ} (hx : 3 ≤ x) {U' : ℝ} (hU' : 2 ≤ U') {Q : ℕ}
    (hQx : (Q : ℝ) ≤ x) {m : ℕ} (hm : m ∈ Icc 1 Q) :
    ((m : ℝ) / m.totient) * ∑ χ ∈ primChars m, ‖psiw x χ‖ ≤
      (if m = 1 then x * Real.log x else 0) + 49 * Real.log x ^ 3 * U' ^ 2 * ((m : ℝ) * √(m : ℝ))
      + ∑ j ∈ range (Nat.log 2 ⌊x⌋₊ + 1),
          ((m : ℝ) / m.totient) * ∑ χ ∈ primChars m, ‖core_B x χ ⌊U'⌋₊ j‖ := by
  rw [mem_Icc] at hm
  have hl := core_one_le_log hx
  have hw0 : 0 ≤ (m : ℝ) / m.totient := by positivity
  have : NeZero m := ⟨by omega⟩
  have hφ : 0 < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hcard : ((m : ℝ) / m.totient) * (primChars m).card ≤ m := by
    have := core_card_primChars_le m
    calc ((m : ℝ) / m.totient) * (primChars m).card ≤ ((m : ℝ) / m.totient) * m.totient :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast this) hw0
      _ = m := div_mul_cancel₀ _ hφ.ne'
  have hB0 : 0 ≤ ∑ j ∈ range (Nat.log 2 ⌊x⌋₊ + 1),
      ((m : ℝ) / m.totient) * ∑ χ ∈ primChars m, ‖core_B x χ ⌊U'⌋₊ j‖ :=
    sum_nonneg fun j _ => mul_nonneg hw0 (sum_nonneg fun χ _ => norm_nonneg _)
  have hE0 : 0 ≤ 49 * Real.log x ^ 3 * U' ^ 2 * ((m : ℝ) * √(m : ℝ)) := by
    have : 0 ≤ Real.log x := by linarith
    positivity
  rcases eq_or_lt_of_le hm.1 with h1 | h2
  · rw [ite_eq_left h1.symm]
    have hw1 : (m : ℝ) / (m.totient : ℝ) = 1 := by rw [← h1]; simp
    have hc1 : ((primChars m).card : ℝ) ≤ 1 := by
      have := core_card_primChars_le m
      have ht : m.totient = 1 := by rw [← h1, Nat.totient_one]
      rw [ht] at this
      exact_mod_cast this
    have hsum : ∑ χ ∈ primChars m, ‖psiw x χ‖ ≤ x * Real.log x := by
      calc ∑ χ ∈ primChars m, ‖psiw x χ‖ ≤ ∑ χ ∈ primChars m, x * Real.log x :=
            sum_le_sum fun χ _ => core_psiw_trivial (by linarith) χ
        _ = ((primChars m).card : ℝ) * (x * Real.log x) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ 1 * (x * Real.log x) :=
            mul_le_mul_of_nonneg_right hc1 (mul_nonneg (by linarith) (by linarith))
        _ = x * Real.log x := one_mul _
    have hfin : (m : ℝ) / (m.totient : ℝ) * ∑ χ ∈ primChars m, ‖psiw x χ‖
        ≤ x * Real.log x := by
      rw [hw1, one_mul]
      exact hsum
    linarith
  · rw [ite_eq_right (by omega), zero_add]
    have hpt : ∀ χ ∈ primChars m, ‖psiw x χ‖ ≤
        (Real.log x * ⌊U'⌋₊ + (⌊U'⌋₊ + Real.log x * (⌊U'⌋₊ : ℝ) ^ 2) *
          (3 * (1 + Real.log x) * (2 * √(m : ℝ) * (1 + Real.log m))))
        + ∑ j ∈ range (Nat.log 2 ⌊x⌋₊ + 1), ‖core_B x χ ⌊U'⌋₊ j‖ := fun χ hχ =>
      core_pointwise h2 χ (core_isPrimitive_of_mem hχ) hx hU'
    have hE := core_E_bound hm.1 hx ((Nat.cast_le.2 hm.2).trans hQx) hU'
    set E := Real.log x * ⌊U'⌋₊ + (⌊U'⌋₊ + Real.log x * (⌊U'⌋₊ : ℝ) ^ 2) *
          (3 * (1 + Real.log x) * (2 * √(m : ℝ) * (1 + Real.log m))) with hEdef
    have hEnn : 0 ≤ E := by
      have : 0 ≤ Real.log x := by linarith
      have : 0 ≤ Real.log m := Real.log_natCast_nonneg m
      positivity
    calc ((m : ℝ) / m.totient) * ∑ χ ∈ primChars m, ‖psiw x χ‖
        ≤ ((m : ℝ) / m.totient) * ∑ χ ∈ primChars m,
            (E + ∑ j ∈ range (Nat.log 2 ⌊x⌋₊ + 1), ‖core_B x χ ⌊U'⌋₊ j‖) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hpt) hw0
      _ = ((m : ℝ) / m.totient) * (primChars m).card * E
          + ∑ j ∈ range (Nat.log 2 ⌊x⌋₊ + 1),
              ((m : ℝ) / m.totient) * ∑ χ ∈ primChars m, ‖core_B x χ ⌊U'⌋₊ j‖ := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm, mul_add, mul_sum]
          ring
      _ ≤ (m : ℝ) * (49 * Real.log x ^ 3 * U' ^ 2 * √(m : ℝ))
          + ∑ j ∈ range (Nat.log 2 ⌊x⌋₊ + 1),
              ((m : ℝ) / m.totient) * ∑ χ ∈ primChars m, ‖core_B x χ ⌊U'⌋₊ j‖ := by
          gcongr
      _ = 49 * Real.log x ^ 3 * U' ^ 2 * ((m : ℝ) * √(m : ℝ))
          + ∑ j ∈ range (Nat.log 2 ⌊x⌋₊ + 1),
              ((m : ℝ) / m.totient) * ∑ χ ∈ primChars m, ‖core_B x χ ⌊U'⌋₊ j‖ := by ring

private theorem core_main {x : ℝ} (hx : 3 ≤ x) {U' : ℝ} (hU' : 2 ≤ U') {Q : ℕ} (hQ : 1 ≤ Q)
    (hQx : (Q : ℝ) ≤ x) :
    ∑ m ∈ Icc 1 Q, ((m : ℝ) / m.totient) * ∑ χ ∈ primChars m, ‖psiw x χ‖
      ≤ 140 * Real.log x ^ 3 *
          (x + Q * x / √U' + (Q : ℝ) ^ 2 * √x + U' ^ 2 * ((Q : ℝ) ^ 2 * √(Q : ℝ))) := by
  have hl := core_one_le_log hx
  refine (sum_le_sum fun m hm => core_term_bound hx hU' hQx hm).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_comm]
  set ℓ := Real.log x with hℓ
  set a := x + Q * x / √U' + (Q : ℝ) ^ 2 * √x with ha
  have s1 : ∑ m ∈ Icc 1 Q, (if m = 1 then x * ℓ else 0) = x * ℓ := by
    rw [sum_ite_eq']
    rw [ite_eq_left (mem_Icc.2 ⟨le_rfl, hQ⟩)]
  have s2 : ∑ m ∈ Icc 1 Q, 49 * ℓ ^ 3 * U' ^ 2 * ((m : ℝ) * √(m : ℝ))
      ≤ 49 * ℓ ^ 3 * U' ^ 2 * ((Q : ℝ) ^ 2 * √(Q : ℝ)) := by
    calc ∑ m ∈ Icc 1 Q, 49 * ℓ ^ 3 * U' ^ 2 * ((m : ℝ) * √(m : ℝ))
        ≤ ∑ m ∈ Icc 1 Q, 49 * ℓ ^ 3 * U' ^ 2 * ((Q : ℝ) * √(Q : ℝ)) := by
          refine sum_le_sum fun m hm => ?_
          have hmQ : (m : ℝ) ≤ Q := by exact_mod_cast (mem_Icc.1 hm).2
          have : 0 ≤ ℓ := by linarith
          gcongr
      _ = 49 * ℓ ^ 3 * U' ^ 2 * ((Q : ℝ) ^ 2 * √(Q : ℝ)) := by
          rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
          simp only [add_tsub_cancel_right]
          ring
  have s3 : ∑ j ∈ range (Nat.log 2 ⌊x⌋₊ + 1), ∑ m ∈ Icc 1 Q,
      ((m : ℝ) / m.totient) * ∑ χ ∈ primChars m, ‖core_B x χ ⌊U'⌋₊ j‖
      ≤ (3 * ℓ) * (30 * ℓ ^ 2 * a) := by
    calc _ ≤ ∑ j ∈ range (Nat.log 2 ⌊x⌋₊ + 1), 30 * ℓ ^ 2 * a :=
          sum_le_sum fun j _ => core_block hx hU' Q j
      _ = ((Nat.log 2 ⌊x⌋₊ + 1 : ℕ) : ℝ) * (30 * ℓ ^ 2 * a) := by
          rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ (3 * ℓ) * (30 * ℓ ^ 2 * a) := by
          refine mul_le_mul_of_nonneg_right (core_J_bound hx) ?_
          have : 0 ≤ a := by positivity
          positivity
  rw [s1]
  have hx0 : 0 ≤ x := by linarith
  have ha0 : x ≤ a := by
    have : 0 ≤ Q * x / √U' := by positivity
    have : 0 ≤ (Q : ℝ) ^ 2 * √x := by positivity
    linarith
  have hl3 : ℓ ≤ ℓ ^ 3 := le_self_pow₀ hl (by norm_num)
  have hb : 0 ≤ U' ^ 2 * ((Q : ℝ) ^ 2 * √(Q : ℝ)) := by positivity
  have hl30 : 0 ≤ ℓ ^ 3 := by positivity
  have e1 : x * ℓ ≤ ℓ ^ 3 * a := by
    calc x * ℓ ≤ a * ℓ ^ 3 := mul_le_mul ha0 hl3 (by linarith) (by linarith)
      _ = ℓ ^ 3 * a := mul_comm _ _
  have e2 : (3 * ℓ) * (30 * ℓ ^ 2 * a) = 90 * (ℓ ^ 3 * a) := by ring
  have e3 : 49 * ℓ ^ 3 * U' ^ 2 * ((Q : ℝ) ^ 2 * √(Q : ℝ))
      = 49 * (ℓ ^ 3 * (U' ^ 2 * ((Q : ℝ) ^ 2 * √(Q : ℝ)))) := by ring
  have e4 : 140 * ℓ ^ 3 * (a + U' ^ 2 * ((Q : ℝ) ^ 2 * √(Q : ℝ)))
      = 140 * (ℓ ^ 3 * a) + 140 * (ℓ ^ 3 * (U' ^ 2 * ((Q : ℝ) ^ 2 * √(Q : ℝ)))) := by ring
  have e5 : 0 ≤ ℓ ^ 3 * a := mul_nonneg hl30 (by linarith)
  have e6 : 0 ≤ ℓ ^ 3 * (U' ^ 2 * ((Q : ℝ) ^ 2 * √(Q : ℝ))) := mul_nonneg hl30 hb
  rw [e4]
  linarith

private theorem core_bound : ∃ C K : ℝ, ∀ᶠ x : ℝ in atTop, ∀ U : ℝ, 2 ≤ U → U ^ 2 ≤ x →
    ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ x →
      ∑ m ∈ Icc 1 Q, ((m : ℝ) / m.totient) * ∑ χ ∈ primChars m, ‖psiw x χ‖
        ≤ C * Real.log x ^ K *
          (x + Q * x / √U + (Q : ℝ) ^ 2 * √x + U ^ 2 * (Q : ℝ) ^ ((5 : ℝ) / 2)) := by
  refine ⟨140, 3, ?_⟩
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx U hU _ Q hQ hQx
  have h1 : Real.log x ^ (3 : ℝ) = Real.log x ^ (3 : ℕ) := by
    exact_mod_cast Real.rpow_natCast (Real.log x) 3
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h2 : (Q : ℝ) ^ ((5 : ℝ) / 2) = (Q : ℝ) ^ 2 * √(Q : ℝ) := by
    rw [show (5 : ℝ) / 2 = 2 + 1 / 2 by norm_num, Real.rpow_add hQ0, Real.rpow_two,
      Real.sqrt_eq_rpow]
  rw [h1, h2]
  exact core_main hx hU hQ hQx

end VaughanIdentity

section BombieriVinogradov

open Real Finset Filter


open ArithmeticFunction in
/-- Prime-power sum over `n` not coprime to `m`. -/
private def bva_E (x : ℝ) (m : ℕ) : ℝ :=
  ∑ n ∈ (range (⌊x⌋₊ + 1)).filter (fun n : ℕ => ¬ n.Coprime m), vonMangoldt n

open ArithmeticFunction in
/-- Von Mangoldt sum over the non-primes up to `x`. -/
private def bva_ppE (x : ℝ) : ℝ :=
  ∑ n ∈ (range (⌊x⌋₊ + 1)).filter (fun n : ℕ => ¬ n.Prime), vonMangoldt n

private theorem bva_mem_primChars {m : ℕ} (χ : DirichletCharacter ℂ m) :
    χ ∈ primChars m ↔ χ.IsPrimitive := by
  unfold primChars; simp

private theorem bva_natlog_le {x : ℝ} (hx : 1 ≤ x) : (Nat.log 2 ⌊x⌋₊ : ℝ) ≤ 2 * Real.log x := by
  have h0 : ⌊x⌋₊ ≠ 0 := (Nat.floor_pos.mpr hx).ne'
  have h1 : (2 : ℝ) ^ Nat.log 2 ⌊x⌋₊ ≤ x := by
    have := Nat.pow_log_le_self 2 h0
    calc (2 : ℝ) ^ Nat.log 2 ⌊x⌋₊ = ((2 ^ Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast this
      _ ≤ x := Nat.floor_le (by linarith)
  have h2 := Real.le_log_of_pow_le (by norm_num : (0 : ℝ) < 2) h1
  have h3 := Real.log_two_gt_d9
  have h4 : (0 : ℝ) ≤ Nat.log 2 ⌊x⌋₊ := Nat.cast_nonneg _
  nlinarith

open ArithmeticFunction in
private theorem bva_E_le (x : ℝ) {m : ℕ} (hm : m ≠ 0) :
    bva_E x m ≤ Real.log m * (Nat.log 2 ⌊x⌋₊ : ℝ) := by
  classical
  set K := Nat.log 2 ⌊x⌋₊
  set T := m.primeFactors ×ˢ Icc 1 K
  unfold bva_E
  rw [← Finset.sum_filter_of_ne (p := IsPrimePow) (fun n _ hn => by
    by_contra h; exact hn (vonMangoldt_eq_zero_iff.mpr h))]
  have hsub : ((range (⌊x⌋₊ + 1)).filter (fun n : ℕ => ¬ n.Coprime m)).filter IsPrimePow ⊆
      T.image (fun t => t.1 ^ t.2) := by
    intro n hn
    simp only [mem_filter, mem_range] at hn
    obtain ⟨⟨hnx, hcop⟩, hpp⟩ := hn
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    refine mem_image.mpr ⟨(p, k), ?_, rfl⟩
    have hpm : p ∣ m := by
      by_contra hpm
      exact hcop (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm))
    have hkK : k ≤ K := by
      apply Nat.le_log_of_pow_le one_lt_two
      calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
        _ ≤ ⌊x⌋₊ := by omega
    simp only [T, mem_product, Nat.mem_primeFactors, mem_Icc]
    exact ⟨⟨hp, hpm, hm⟩, hk, hkK⟩
  calc _ ≤ ∑ n ∈ T.image (fun t => t.1 ^ t.2), vonMangoldt n :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)
    _ ≤ ∑ t ∈ T, vonMangoldt (t.1 ^ t.2) :=
        sum_image_le_of_nonneg (fun _ _ => vonMangoldt_nonneg)
    _ = ∑ p ∈ m.primeFactors, ∑ k ∈ Icc 1 K, vonMangoldt (p ^ k) := sum_product _ _ _
    _ = ∑ p ∈ m.primeFactors, (K : ℝ) * Real.log p := by
        refine sum_congr rfl fun p hp => ?_
        have hpp := Nat.prime_of_mem_primeFactors hp
        rw [sum_congr rfl (g := fun _ => Real.log p) (fun k hk => by
          rw [vonMangoldt_apply_pow (by simp at hk; omega), vonMangoldt_apply_prime hpp])]
        simp
    _ = (K : ℝ) * Real.log (∏ p ∈ m.primeFactors, (p : ℝ)) := by
        rw [← mul_sum, Real.log_prod (fun p hp => by
          have := (Nat.prime_of_mem_primeFactors hp).pos; positivity)]
    _ ≤ (K : ℝ) * Real.log m := by
        gcongr
        · exact prod_pos fun p hp => by
            have := (Nat.prime_of_mem_primeFactors hp).pos; positivity
        · rw [← Nat.cast_prod]
          exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)
    _ = _ := mul_comm _ _

open ArithmeticFunction in
private theorem bva_ppE_le {x : ℝ} (hx : 1 ≤ x) :
    bva_ppE x ≤ ((Nat.sqrt ⌊x⌋₊ : ℝ) + 1) * (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log x := by
  classical
  set K := Nat.log 2 ⌊x⌋₊
  set T := ((range (Nat.sqrt ⌊x⌋₊ + 1)).filter Nat.Prime) ×ˢ Icc 2 K
  unfold bva_ppE
  rw [← Finset.sum_filter_of_ne (p := IsPrimePow) (fun n _ hn => by
    by_contra h; exact hn (vonMangoldt_eq_zero_iff.mpr h))]
  have hsub : ((range (⌊x⌋₊ + 1)).filter (fun n : ℕ => ¬ n.Prime)).filter IsPrimePow ⊆
      T.image (fun t => t.1 ^ t.2) := by
    intro n hn
    simp only [mem_filter, mem_range] at hn
    obtain ⟨⟨hnx, hnp⟩, hpp⟩ := hn
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    refine mem_image.mpr ⟨(p, k), ?_, rfl⟩
    have hk2 : 2 ≤ k := by
      rcases Nat.lt_or_ge k 2 with h | h
      · exfalso; apply hnp; obtain rfl : k = 1 := by omega
        simpa using hp
      · exact h
    have hkK : k ≤ K := by
      apply Nat.le_log_of_pow_le one_lt_two
      calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
        _ ≤ ⌊x⌋₊ := by omega
    have hpsq : p ≤ Nat.sqrt ⌊x⌋₊ := by
      rw [Nat.le_sqrt']
      calc p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
        _ ≤ ⌊x⌋₊ := by omega
    simp only [T, mem_product, mem_filter, mem_range, mem_Icc]
    exact ⟨⟨by omega, hp⟩, hk2, hkK⟩
  have hlogp : ∀ t ∈ T, vonMangoldt (t.1 ^ t.2) ≤ Real.log x := by
    intro t ht
    simp only [T, mem_product, mem_filter, mem_range, mem_Icc] at ht
    rw [vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime ht.1.2]
    have hp1 : (1 : ℝ) ≤ t.1 := by exact_mod_cast ht.1.2.one_le
    apply Real.log_le_log (by linarith)
    have h1 : t.1 ≤ ⌊x⌋₊ := (Nat.le_of_lt_succ ht.1.1).trans (Nat.sqrt_le_self _)
    calc (t.1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast h1
      _ ≤ x := Nat.floor_le (by linarith)
  have hcard : (T.card : ℝ) ≤ ((Nat.sqrt ⌊x⌋₊ : ℝ) + 1) * (K : ℝ) := by
    have : T.card ≤ (Nat.sqrt ⌊x⌋₊ + 1) * K := by
      simp only [T, card_product, Nat.card_Icc]
      apply Nat.mul_le_mul
      · exact (card_filter_le _ _).trans (by simp)
      · omega
    exact_mod_cast this
  calc _ ≤ ∑ n ∈ T.image (fun t => t.1 ^ t.2), vonMangoldt n :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)
    _ ≤ ∑ t ∈ T, vonMangoldt (t.1 ^ t.2) :=
        sum_image_le_of_nonneg (fun _ _ => vonMangoldt_nonneg)
    _ ≤ ∑ t ∈ T, Real.log x := sum_le_sum hlogp
    _ = T.card * Real.log x := by simp
    _ ≤ _ := by
        have : 0 ≤ Real.log x := Real.log_nonneg hx
        gcongr

private theorem bva_prod_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) ≤ (S.card : ℝ) + 1 := by
  classical
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have ha := hS a (mem_insert_self a s)
    have ih' := ih (fun p hp => hS p (mem_insert_of_mem hp))
    rw [prod_insert has, card_insert_of_notMem has]
    have hsub : s ⊆ Ico 2 a := fun p hp => by
      simp only [mem_Ico]
      exact ⟨(hS p (mem_insert_of_mem hp)).two_le, hlt p hp⟩
    have hcard : s.card + 2 ≤ a := by
      have := card_le_card hsub
      simp at this
      have := ha.two_le
      omega
    have hcardR : (s.card : ℝ) + 2 ≤ a := by exact_mod_cast hcard
    have hpos : 0 ≤ ∏ p ∈ s, ((p : ℝ) / ((p : ℝ) - 1)) := prod_nonneg fun p hp => by
      have : (2 : ℝ) ≤ p := by exact_mod_cast (hS p (mem_insert_of_mem hp)).two_le
      exact div_nonneg (by linarith) (by linarith)
    have ha1 : (0 : ℝ) < (a : ℝ) - 1 := by linarith
    have hfac : 0 ≤ (a : ℝ) / ((a : ℝ) - 1) := div_nonneg (by linarith) ha1.le
    calc (a : ℝ) / ((a : ℝ) - 1) * ∏ p ∈ s, ((p : ℝ) / ((p : ℝ) - 1))
        ≤ (a : ℝ) / ((a : ℝ) - 1) * ((s.card : ℝ) + 1) := mul_le_mul_of_nonneg_left ih' hfac
      _ ≤ _ := by
        push_cast
        rw [div_mul_eq_mul_div, div_le_iff₀ ha1]
        nlinarith

private theorem bva_div_totient {m : ℕ} (hm : m ≠ 0) :
    (m : ℝ) / (m.totient : ℝ) = ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  have h := Nat.totient_mul_prod_primeFactors m
  have hR : (m.totient : ℝ) * ∏ p ∈ m.primeFactors, (p : ℝ) =
      (m : ℝ) * ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) h
    simp only [Nat.cast_mul, Nat.cast_prod] at this
    rw [this]
    congr 1
    refine prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
  have ht : (0 : ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm)
  have hp1 : 0 < ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) := prod_pos fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  rw [prod_div_distrib, div_eq_div_iff ht.ne' hp1.ne']
  linarith

private theorem bva_card_primeFactors_le {m : ℕ} (hm : m ≠ 0) :
    (m.primeFactors.card : ℝ) ≤ 2 * Real.log m := by
  have h1 : 2 ^ m.primeFactors.card ≤ m := by
    calc 2 ^ m.primeFactors.card ≤ ∏ p ∈ m.primeFactors, p :=
          pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)
  have h2 : (2 : ℝ) ^ m.primeFactors.card ≤ m := by exact_mod_cast h1
  have h3 := Real.le_log_of_pow_le (by norm_num : (0 : ℝ) < 2) h2
  have h4 := Real.log_two_gt_d9
  have h5 : (0 : ℝ) ≤ m.primeFactors.card := Nat.cast_nonneg _
  nlinarith

private theorem bva_inv_totient_le {m : ℕ} (hm : m ≠ 0) :
    1 / (m.totient : ℝ) ≤ (1 + 2 * Real.log m) / m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have ht : (0 : ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm)
  have h := bva_div_totient hm
  have h2 := bva_prod_le m.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have h3 := bva_card_primeFactors_le hm
  have h4 : (m : ℝ) / m.totient ≤ 1 + 2 * Real.log m := by linarith
  rw [div_le_div_iff₀ ht hm0]
  rw [div_le_iff₀ ht] at h4
  linarith

private theorem bva_H_le (N : ℕ) :
    ∑ k ∈ Icc 1 N, 1 / (k.totient : ℝ) ≤ 2 * (1 + Real.log N) ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  calc ∑ k ∈ Icc 1 N, 1 / (k.totient : ℝ) ≤ ∑ k ∈ Icc 1 N, (1 + 2 * Real.log N) * (k : ℝ)⁻¹ := by
        refine sum_le_sum fun k hk => ?_
        have hk' := mem_Icc.mp hk
        have hk0 : k ≠ 0 := by omega
        have hkR : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
        refine (bva_inv_totient_le hk0).trans ?_
        rw [div_eq_mul_inv]
        gcongr
        exact hk'.2
    _ = (1 + 2 * Real.log N) * (harmonic N : ℝ) := by
        rw [← mul_sum, harmonic_eq_sum_Icc]; push_cast; rfl
    _ ≤ (1 + 2 * Real.log N) * (1 + Real.log N) := by
        gcongr
        exact harmonic_le_one_add_log N
    _ ≤ _ := by nlinarith

/-- Weighted von Mangoldt sum in the class `b mod m`. -/
private def bva_psiA (x : ℝ) (m : ℕ) (b : ℤ) : ℝ :=
  ∑ n ∈ (range (⌊x⌋₊ + 1)).filter (fun n : ℕ => (m : ℤ) ∣ (n : ℤ) - b),
    ArithmeticFunction.vonMangoldt n * (1 - n / x)

private theorem bva_w_mem {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : n ∈ range (⌊x⌋₊ + 1)) :
    0 ≤ 1 - (n : ℝ) / x ∧ 1 - (n : ℝ) / x ≤ 1 := by
  have h1 : (n : ℝ) ≤ x := by
    have : n ≤ ⌊x⌋₊ := Nat.lt_succ_iff.mp (mem_range.mp hn)
    exact (Nat.cast_le.mpr this).trans (Nat.floor_le hx.le)
  constructor
  · rw [sub_nonneg, div_le_one hx]; exact h1
  · have : 0 ≤ (n : ℝ) / x := by positivity
    linarith

private theorem bva_psiw_cl {x : ℝ} (hx : 0 < x) {m m₁ : ℕ} (h : m₁ ∣ m)
    (ψ : DirichletCharacter ℂ m₁) :
    ‖psiw x (DirichletCharacter.changeLevel h ψ) - psiw x ψ‖ ≤ bva_E x m := by
  unfold psiw bva_E
  rw [← sum_sub_distrib, sum_filter]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
  obtain ⟨hw0, hw1⟩ := bva_w_mem hx hn
  have hw : ‖((1 - (n : ℝ) / x : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0]; exact hw1
  have hL : ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ = ArithmeticFunction.vonMangoldt n := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  by_cases hcop : n.Coprime m
  · have : DirichletCharacter.changeLevel h ψ n = ψ n := by
      have := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ h (a := (n : ℤ))
        (Nat.isCoprime_iff_coprime.mpr hcop)
      simpa using this
    rw [this, sub_self, norm_zero]
    split_ifs; simp
  · have h0 : DirichletCharacter.changeLevel h ψ n = 0 :=
      MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])
    rw [h0, mul_zero, zero_mul, zero_sub, norm_neg, norm_mul, norm_mul, hL]
    have := DirichletCharacter.norm_le_one ψ (n : ZMod m₁)
    have h0' := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    calc ArithmeticFunction.vonMangoldt n * ‖ψ n‖ * ‖((1 - (n : ℝ) / x : ℝ) : ℂ)‖
        ≤ ArithmeticFunction.vonMangoldt n * 1 * 1 := by gcongr
      _ = _ := by simp [hcop]

private theorem bva_orth (x : ℝ) {m : ℕ} [NeZero m] {b : ℤ} (hb : IsUnit (b : ZMod m)) :
    ((bva_psiA x m b : ℝ) : ℂ) =
      (1 / (m.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ m, χ ((b : ZMod m)⁻¹) * psiw x χ := by
  have hφ : (m.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos m)).ne'
  have key : ∑ χ : DirichletCharacter ℂ m, χ ((b : ZMod m)⁻¹) * psiw x χ =
      ∑ n ∈ range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℂ) *
        ((1 - (n : ℝ) / x : ℝ) : ℂ) *
        (if (b : ZMod m) = (n : ZMod m) then (m.totient : ℂ) else 0) := by
    unfold psiw
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun n _ => ?_
    rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ hb (n : ZMod m), mul_sum]
    refine sum_congr rfl fun χ _ => ?_
    ring
  rw [key, mul_sum]
  unfold bva_psiA
  rw [sum_filter]
  push_cast
  refine sum_congr rfl fun n _ => ?_
  have hiff : (m : ℤ) ∣ (n : ℤ) - b ↔ (b : ZMod m) = (n : ZMod m) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; simp
  by_cases h : (b : ZMod m) = (n : ZMod m)
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]; push_cast; field_simp
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]; simp

private theorem bva_pp {x : ℝ} (hx : 0 < x) (m : ℕ) (b : ℤ) :
    |thw x m b - bva_psiA x m b| ≤ bva_ppE x := by
  set F := (range (⌊x⌋₊ + 1)).filter (fun n : ℕ => (m : ℤ) ∣ (n : ℤ) - b)
  have hset : (range (⌊x⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ (m : ℤ) ∣ (p : ℤ) - b) =
      F.filter Nat.Prime := by
    ext n; simp only [F, mem_filter]; tauto
  have hthw : thw x m b = ∑ n ∈ F.filter Nat.Prime,
      ArithmeticFunction.vonMangoldt n * (1 - n / x) := by
    unfold thw
    rw [hset]
    refine sum_congr rfl fun p hp => ?_
    rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2]
  have hpsi : bva_psiA x m b = ∑ n ∈ F.filter Nat.Prime,
      ArithmeticFunction.vonMangoldt n * (1 - n / x) +
      ∑ n ∈ F.filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n * (1 - n / x) :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have hnn : 0 ≤ ∑ n ∈ F.filter (fun n => ¬ n.Prime),
      ArithmeticFunction.vonMangoldt n * (1 - n / x) := sum_nonneg fun n hn => by
    have := bva_w_mem hx (mem_filter.mp (mem_filter.mp hn).1).1
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg this.1
  have hle : ∑ n ∈ F.filter (fun n => ¬ n.Prime),
      ArithmeticFunction.vonMangoldt n * (1 - n / x) ≤ bva_ppE x := by
    unfold bva_ppE
    calc _ ≤ ∑ n ∈ F.filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n := by
          refine sum_le_sum fun n hn => ?_
          have := bva_w_mem hx (mem_filter.mp (mem_filter.mp hn).1).1
          have h0 := ArithmeticFunction.vonMangoldt_nonneg (n := n)
          nlinarith
      _ ≤ _ := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ =>
            ArithmeticFunction.vonMangoldt_nonneg
          intro n hn
          simp only [F, mem_filter] at hn ⊢
          exact ⟨hn.1.1, hn.2⟩
  rw [hthw, hpsi, abs_le]
  constructor <;> linarith

private theorem bva_small_psiw (x : ℝ) {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (hψ : ψ ≠ 1)
    {ε : ℝ} (hε : ∀ r : ZMod q, IsUnit r →
      |PerronKernel.firstMean (ArithmeticFunction.vonMangoldt.residueClass r) x -
        x / (2 * q.totient)| ≤ ε) :
    ‖psiw x ψ‖ ≤ q * ε := by
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε 1 isUnit_one)
  set c : ℝ := x / (2 * q.totient)
  have hF : ∀ r : ZMod q, ∑ n ∈ (range (⌊x⌋₊ + 1)).filter (fun n : ℕ => (n : ZMod q) = r),
      (ArithmeticFunction.vonMangoldt n : ℂ) * ψ n * ((1 - (n : ℝ) / x : ℝ) : ℂ) =
      ψ r * ((PerronKernel.firstMean
        (ArithmeticFunction.vonMangoldt.residueClass r) x : ℝ) : ℂ) := by
    intro r
    unfold PerronKernel.firstMean
    rw [Complex.ofReal_sum, mul_sum, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply,
      Set.mem_ofPred_eq]
    split_ifs with h
    · rw [h]; push_cast; ring
    · simp
  have h1 : psiw x ψ = ∑ r : ZMod q, ψ r * ((PerronKernel.firstMean
      (ArithmeticFunction.vonMangoldt.residueClass r) x : ℝ) : ℂ) := by
    unfold psiw
    rw [← sum_fiberwise (range _) (fun n : ℕ => (n : ZMod q))]
    exact sum_congr rfl fun r _ => hF r
  have h2 : ∑ r : ZMod q, ψ r * ((c : ℝ) : ℂ) = 0 := by
    rw [← sum_mul, MulChar.sum_eq_zero_of_ne_one hψ, zero_mul]
  have hsum : psiw x ψ = ∑ r : ZMod q, ψ r * ((PerronKernel.firstMean
      (ArithmeticFunction.vonMangoldt.residueClass r) x - c : ℝ) : ℂ) := by
    rw [h1]
    simp_rw [Complex.ofReal_sub, mul_sub, sum_sub_distrib, h2, sub_zero]
  rw [hsum]
  calc _ ≤ ∑ r : ZMod q, ε := (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
    _ = q * ε := by simp [ZMod.card]
  by_cases hr : IsUnit r
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have := DirichletCharacter.norm_le_one ψ r
    calc ‖ψ r‖ * |PerronKernel.firstMean (ArithmeticFunction.vonMangoldt.residueClass r) x - c|
        ≤ 1 * ε := by gcongr; exact hε r hr
      _ = ε := one_mul _
  · rw [MulChar.map_nonunit ψ hr, zero_mul, norm_zero]; exact hε0

private theorem bva_SW (x : ℝ) :
    psiw x (1 : DirichletCharacter ℂ 1) = ((PerronKernel.firstMean
      (ArithmeticFunction.vonMangoldt.residueClass (0 : ZMod 1)) x : ℝ) : ℂ) := by
  unfold psiw PerronKernel.firstMean
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun n _ => ?_
  have h1 : (1 : DirichletCharacter ℂ 1) n = 1 := MulChar.one_apply (isUnit_of_subsingleton _)
  have h2 : ArithmeticFunction.vonMangoldt.residueClass (0 : ZMod 1) n =
      ArithmeticFunction.vonMangoldt n := by
    simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply,
      Set.mem_ofPred_eq, Subsingleton.elim (n : ZMod 1) 0, ite_true]
  rw [h1, h2]; push_cast; ring

/-- Sum of `‖psiw‖` over the primitive characters mod `m`. -/
private def bva_P (x : ℝ) (m : ℕ) : ℝ := ∑ ψ ∈ primChars m, ‖psiw x ψ‖

/-- Error of the prime number theorem with the Riesz weight. -/
private def bva_SWerr (x : ℝ) : ℝ := ‖psiw x (1 : DirichletCharacter ℂ 1) - ((x / 2 : ℝ) : ℂ)‖

private theorem bva_P_nonneg (x : ℝ) (m : ℕ) : 0 ≤ bva_P x m :=
  sum_nonneg fun _ _ => norm_nonneg _

private theorem bva_E_nonneg (x : ℝ) (m : ℕ) : 0 ≤ bva_E x m :=
  sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg

private theorem bva_card_primChars_le {m : ℕ} (hm : m ≠ 0) : (primChars m).card ≤ m.totient := by
  have : NeZero m := ⟨hm⟩
  calc (primChars m).card ≤ (Finset.univ : Finset (DirichletCharacter ℂ m)).card :=
        card_le_card (subset_univ _)
    _ = m.totient := by
        rw [card_univ, ← Nat.card_eq_fintype_card]
        exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ m

open Classical in
private theorem bva_sum_nontriv {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : m ≠ 0) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ m)).erase 1, ‖psiw x χ‖ ≤
      ∑ m₁ ∈ m.divisors.filter (· ≠ 1), bva_P x m₁ + m * bva_E x m := by
  classical
  have : NeZero m := ⟨hm⟩
  let F : (Σ m₁ : ℕ, DirichletCharacter ℂ m₁) → DirichletCharacter ℂ m := fun σ =>
    if h : σ.1 ∣ m then DirichletCharacter.changeLevel h σ.2 else 1
  let Sg := (m.divisors.filter (· ≠ 1)).sigma (fun m₁ => primChars m₁)
  have hsub : (Finset.univ : Finset (DirichletCharacter ℂ m)).erase 1 ⊆ Sg.image F := by
    intro χ hχ
    have hχ1 : χ ≠ 1 := (mem_erase.mp hχ).1
    refine mem_image.mpr ⟨⟨χ.conductor, χ.primitiveCharacter⟩, ?_, ?_⟩
    · simp only [Sg, mem_sigma, mem_filter, Nat.mem_divisors]
      refine ⟨⟨⟨χ.conductor_dvd_level, hm⟩, ?_⟩, ?_⟩
      · exact fun h => hχ1 (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h)
      · exact (bva_mem_primChars _).mpr χ.primitiveCharacter_isPrimitive
    · simp only [F, dite_eq_left χ.conductor_dvd_level]
      exact χ.changeLevel_primitiveCharacter
  have hF : ∀ σ ∈ Sg, ‖psiw x (F σ)‖ ≤ ‖psiw x σ.2‖ + bva_E x m := by
    intro σ hσ
    have hd : σ.1 ∣ m := by
      simp only [Sg, mem_sigma, mem_filter, Nat.mem_divisors] at hσ
      exact hσ.1.1.1
    simp only [F, dite_eq_left hd]
    have := bva_psiw_cl hx hd σ.2
    have h3 := norm_sub_norm_le (psiw x (DirichletCharacter.changeLevel hd σ.2)) (psiw x σ.2)
    linarith
  have hcard : ∑ m₁ ∈ m.divisors.filter (· ≠ 1), ((primChars m₁).card : ℝ) ≤ m := by
    have h1 : ∑ m₁ ∈ m.divisors.filter (· ≠ 1), (primChars m₁).card ≤
        ∑ m₁ ∈ m.divisors, m₁.totient := by
      calc _ ≤ ∑ m₁ ∈ m.divisors.filter (· ≠ 1), m₁.totient := sum_le_sum fun m₁ hm₁ =>
            bva_card_primChars_le (Nat.pos_of_mem_divisors (mem_filter.mp hm₁).1).ne'
        _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
    rw [Nat.sum_totient] at h1
    exact_mod_cast h1
  calc _ ≤ ∑ χ ∈ Sg.image F, ‖psiw x χ‖ :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _
    _ ≤ ∑ σ ∈ Sg, ‖psiw x (F σ)‖ := sum_image_le_of_nonneg fun _ _ => norm_nonneg _
    _ ≤ ∑ σ ∈ Sg, (‖psiw x σ.2‖ + bva_E x m) := sum_le_sum hF
    _ = ∑ m₁ ∈ m.divisors.filter (· ≠ 1), (bva_P x m₁ + (primChars m₁).card * bva_E x m) := by
        rw [sum_sigma]
        refine sum_congr rfl fun m₁ _ => ?_
        rw [sum_add_distrib, bva_P]
        simp only [sum_const, nsmul_eq_mul]
    _ = ∑ m₁ ∈ m.divisors.filter (· ≠ 1), bva_P x m₁ +
          (∑ m₁ ∈ m.divisors.filter (· ≠ 1), ((primChars m₁).card : ℝ)) * bva_E x m := by
        rw [sum_add_distrib, sum_mul]
    _ ≤ _ := by
        gcongr
        exact bva_E_nonneg x m

open Classical in
private theorem bva_per_m {x : ℝ} (hx : 0 < x) {a : ℤ} {m : ℕ} (hm : m ≠ 0)
    (hcop : Nat.Coprime m a.natAbs) :
    |rem a x m| ≤ bva_ppE x +
      (bva_SWerr x + ∑ m₁ ∈ m.divisors.filter (· ≠ 1), bva_P x m₁) / m.totient +
      (m + 1) * bva_E x m := by
  classical
  have : NeZero m := ⟨hm⟩
  have hb : IsUnit (((-a : ℤ)) : ZMod m) := by
    rw [ZMod.isUnit_intCast_iff_isCoprime, Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs]
    simpa using hcop
  have htot : (0 : ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm)
  have htot1 : (1 : ℝ) ≤ m.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm)
  obtain ⟨B, hB⟩ : ∃ B : ZMod m, B = (((-a : ℤ)) : ZMod m) := ⟨_, rfl⟩
  rw [← hB] at hb
  have hBinv : IsUnit B⁻¹ := by
    obtain ⟨u, hu⟩ := hb
    rw [← hu, ZMod.inv_coe_unit]
    exact Units.isUnit _
  obtain ⟨S, hS⟩ : ∃ S : ℂ, S = ∑ χ : DirichletCharacter ℂ m, χ B⁻¹ * psiw x χ := ⟨_, rfl⟩
  have horth := bva_orth x (m := m) (b := -a) (hB ▸ hb)
  rw [← hB, ← hS] at horth
  -- split off the trivial character
  have hsplit : S = psiw x (1 : DirichletCharacter ℂ m) +
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ m)).erase 1, χ B⁻¹ * psiw x χ := by
    rw [hS, ← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ m)), MulChar.one_apply hBinv,
      one_mul]
  have hR : ‖∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ m)).erase 1, χ B⁻¹ * psiw x χ‖ ≤
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ m)).erase 1, ‖psiw x χ‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
    rw [norm_mul]
    have := DirichletCharacter.norm_le_one χ B⁻¹
    calc ‖χ B⁻¹‖ * ‖psiw x χ‖ ≤ 1 * ‖psiw x χ‖ := by gcongr
      _ = _ := one_mul _
  have h1 : ‖psiw x (1 : DirichletCharacter ℂ m) - ((x / 2 : ℝ) : ℂ)‖ ≤
      bva_E x m + bva_SWerr x := by
    have hcl := bva_psiw_cl hx (one_dvd m) (1 : DirichletCharacter ℂ 1)
    rw [DirichletCharacter.changeLevel_one] at hcl
    unfold bva_SWerr
    calc _ = ‖(psiw x (1 : DirichletCharacter ℂ m) - psiw x (1 : DirichletCharacter ℂ 1)) +
          (psiw x (1 : DirichletCharacter ℂ 1) - ((x / 2 : ℝ) : ℂ))‖ := by ring_nf
      _ ≤ _ := (norm_add_le _ _).trans (by gcongr)
  have hnt := bva_sum_nontriv hx hm
  -- the main inequality for psiA
  have hA : |bva_psiA x m (-a) - x / (2 * m.totient)| ≤
      (bva_SWerr x + bva_E x m + ∑ m₁ ∈ m.divisors.filter (· ≠ 1), bva_P x m₁ +
        m * bva_E x m) / m.totient := by
    have heq : ((bva_psiA x m (-a) - x / (2 * m.totient) : ℝ) : ℂ) =
        (1 / (m.totient : ℂ)) * (S - ((x / 2 : ℝ) : ℂ)) := by
      rw [Complex.ofReal_sub, horth]
      have : (m.totient : ℂ) ≠ 0 := by exact_mod_cast htot.ne'
      push_cast
      field_simp
    have hn : ‖S - ((x / 2 : ℝ) : ℂ)‖ ≤ bva_SWerr x + bva_E x m +
        ∑ m₁ ∈ m.divisors.filter (· ≠ 1), bva_P x m₁ + m * bva_E x m := by
      rw [hsplit]
      calc _ = ‖(psiw x (1 : DirichletCharacter ℂ m) - ((x / 2 : ℝ) : ℂ)) +
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ m)).erase 1, χ B⁻¹ * psiw x χ‖ := by
            ring_nf
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
    rw [← Real.norm_eq_abs, ← Complex.norm_real, heq, norm_mul, norm_div, norm_one,
      Complex.norm_natCast,
      div_mul_eq_mul_div, one_mul]
    gcongr
  have hpp := bva_pp hx m (-a)
  have hE := bva_E_nonneg x m
  have hEm : (bva_E x m + m * bva_E x m) / m.totient ≤ (m + 1) * bva_E x m := by
    rw [div_le_iff₀ htot]
    nlinarith [mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ m + 1) hE) (sub_nonneg.mpr htot1)]
  unfold rem
  calc |thw x m (-a) - x / (2 * m.totient)| ≤ |thw x m (-a) - bva_psiA x m (-a)| +
        |bva_psiA x m (-a) - x / (2 * m.totient)| := abs_sub_le _ _ _
    _ ≤ _ := by
        have : (bva_SWerr x + bva_E x m + ∑ m₁ ∈ m.divisors.filter (· ≠ 1), bva_P x m₁ +
            m * bva_E x m) / m.totient = (bva_SWerr x + ∑ m₁ ∈ m.divisors.filter (· ≠ 1),
            bva_P x m₁) / m.totient + (bva_E x m + m * bva_E x m) / m.totient := by ring
        linarith

private theorem bva_swap (P : ℕ → ℝ) (hP : ∀ m, 0 ≤ P m) (N : ℕ) :
    ∑ m ∈ Icc 1 N, (∑ m₁ ∈ m.divisors.filter (· ≠ 1), P m₁) / m.totient ≤
      (∑ k ∈ Icc 1 N, 1 / (k.totient : ℝ)) * ∑ m₁ ∈ Icc 2 N, P m₁ / m₁.totient := by
  have h1 : ∑ m ∈ Icc 1 N, (∑ m₁ ∈ m.divisors.filter (· ≠ 1), P m₁) / m.totient =
      ∑ m₁ ∈ Icc 2 N, ∑ m ∈ (Icc 1 N).filter (m₁ ∣ ·), P m₁ / m.totient := by
    simp_rw [sum_div]
    refine sum_comm' fun m m₁ => ?_
    simp only [mem_Icc, mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨hd, -⟩, hne⟩
      have := Nat.le_of_dvd (by omega) hd
      have : m₁ ≠ 0 := by rintro rfl; simp at hd; omega
      exact ⟨⟨⟨h1, h2⟩, hd⟩, by omega, by omega⟩
    · rintro ⟨⟨⟨h1, h2⟩, hd⟩, h3, h4⟩
      exact ⟨⟨h1, h2⟩, ⟨hd, by omega⟩, by omega⟩
  rw [h1, mul_sum]
  refine sum_le_sum fun m₁ hm₁ => ?_
  have hm₁' := mem_Icc.mp hm₁
  have hφ1 : (0 : ℝ) < m₁.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hsub : (Icc 1 N).filter (m₁ ∣ ·) ⊆ (Icc 1 N).image (m₁ * ·) := by
    intro m hm
    simp only [mem_filter, mem_Icc] at hm
    obtain ⟨⟨h1, h2⟩, k, rfl⟩ := hm
    refine mem_image.mpr ⟨k, mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at h1
      · exact hk
    · calc k ≤ m₁ * k := Nat.le_mul_of_pos_left k (by omega)
        _ ≤ N := h2
  have hnn : ∀ m : ℕ, (0 : ℝ) ≤ 1 / (m.totient : ℝ) := fun m => by positivity
  calc ∑ m ∈ (Icc 1 N).filter (m₁ ∣ ·), P m₁ / m.totient
      = P m₁ * ∑ m ∈ (Icc 1 N).filter (m₁ ∣ ·), 1 / (m.totient : ℝ) := by
        rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
    _ ≤ P m₁ * ∑ m ∈ (Icc 1 N).image (m₁ * ·), 1 / (m.totient : ℝ) := by
        exact mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hnn _) (hP m₁)
    _ ≤ P m₁ * ∑ k ∈ Icc 1 N, 1 / ((m₁ * k).totient : ℝ) := by
        exact mul_le_mul_of_nonneg_left (sum_image_le_of_nonneg fun _ _ => hnn _) (hP m₁)
    _ ≤ P m₁ * ∑ k ∈ Icc 1 N, 1 / (m₁.totient : ℝ) * (1 / (k.totient : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun k hk => ?_) (hP m₁)
        · have hk' := mem_Icc.mp hk
          have hφk : (0 : ℝ) < k.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
          rw [one_div_mul_one_div, one_div_le_one_div (by
            exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos (by omega) (by omega))) (by positivity)]
          exact_mod_cast Nat.totient_super_multiplicative m₁ k
    _ = _ := by rw [← mul_sum]; ring

private theorem bva_blocks (g : ℕ → ℝ) (N₁ : ℕ) (J : ℕ) :
    ∑ m ∈ Ioc N₁ (N₁ * 2 ^ J), g m =
      ∑ j ∈ range J, ∑ m ∈ Ioc (N₁ * 2 ^ j) (N₁ * 2 ^ (j + 1)), g m := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, ← ih, sum_Ioc_consecutive]
    · exact Nat.le_mul_of_pos_right N₁ (by positivity)
    · exact Nat.mul_le_mul_left N₁ (Nat.pow_le_pow_right (by norm_num) (by omega))

private theorem bva_dyadic (f : ℕ → ℝ) (hf : ∀ m, 0 ≤ f m) {N₁ : ℕ} (hN₁ : 1 ≤ N₁) {N J : ℕ}
    (hNJ : N ≤ N₁ * 2 ^ J) :
    ∑ m ∈ Ioc N₁ N, f m / m ≤ ∑ j ∈ range J, (1 / ((N₁ * 2 ^ j : ℕ) : ℝ)) *
      ∑ m ∈ Icc 1 (N₁ * 2 ^ (j + 1)), f m := by
  have hnn : ∀ m : ℕ, 0 ≤ f m / m := fun m => div_nonneg (hf m) (Nat.cast_nonneg _)
  calc ∑ m ∈ Ioc N₁ N, f m / m ≤ ∑ m ∈ Ioc N₁ (N₁ * 2 ^ J), f m / m :=
        sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right hNJ) fun _ _ _ => hnn _
    _ = _ := bva_blocks _ N₁ J
    _ ≤ _ := by
        refine sum_le_sum fun j _ => ?_
        have hM : (0 : ℝ) < ((N₁ * 2 ^ j : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_pos (by omega) (by positivity)
        calc ∑ m ∈ Ioc (N₁ * 2 ^ j) (N₁ * 2 ^ (j + 1)), f m / m
            ≤ ∑ m ∈ Ioc (N₁ * 2 ^ j) (N₁ * 2 ^ (j + 1)),
                (1 / ((N₁ * 2 ^ j : ℕ) : ℝ)) * f m := by
              refine sum_le_sum fun m hm => ?_
              have hm' := mem_Ioc.mp hm
              have hmM : ((N₁ * 2 ^ j : ℕ) : ℝ) ≤ m := by exact_mod_cast hm'.1.le
              rw [div_eq_inv_mul, one_div]
              gcongr
              exact hf m
          _ ≤ ∑ m ∈ Icc 1 (N₁ * 2 ^ (j + 1)), (1 / ((N₁ * 2 ^ j : ℕ) : ℝ)) * f m := by
              refine sum_le_sum_of_subset_of_nonneg ?_ fun m _ _ =>
                mul_nonneg (by positivity) (hf m)
              intro m hm
              have hm' := mem_Ioc.mp hm
              exact mem_Icc.mpr ⟨by omega, hm'.2⟩
          _ = _ := by rw [mul_sum]

private theorem bva_small_total {x lam ε : ℝ} {N₁ : ℕ} (hN₁ : (N₁ : ℝ) ≤ lam) (hε : 0 ≤ ε)
    (hSW : ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ lam → ∀ r : ZMod q, IsUnit r →
      |PerronKernel.firstMean (ArithmeticFunction.vonMangoldt.residueClass r) x -
        x / (2 * q.totient)| ≤ ε) :
    ∑ m₁ ∈ Icc 2 N₁, bva_P x m₁ / m₁.totient ≤ lam ^ 2 * ε := by
  have hper : ∀ m₁ ∈ Icc 2 N₁, bva_P x m₁ / m₁.totient ≤ N₁ * ε := by
    intro m₁ hm₁
    have hm₁' := mem_Icc.mp hm₁
    have : NeZero m₁ := ⟨by omega⟩
    have hφ : (0 : ℝ) < m₁.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hq : (m₁ : ℝ) ≤ lam := (Nat.cast_le.mpr hm₁'.2).trans hN₁
    have hψ : ∀ ψ ∈ primChars m₁, ‖psiw x ψ‖ ≤ m₁ * ε := by
      intro ψ hψ
      have hprim := (bva_mem_primChars ψ).mp hψ
      have hne : ψ ≠ 1 := by
        rintro rfl
        rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hprim
        omega
      exact bva_small_psiw x ψ hne (hSW m₁ hq)
    have hP : bva_P x m₁ ≤ m₁.totient * (m₁ * ε) := by
      unfold bva_P
      calc _ ≤ ∑ ψ ∈ primChars m₁, (m₁ : ℝ) * ε := sum_le_sum hψ
        _ = (primChars m₁).card * ((m₁ : ℝ) * ε) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := by
          gcongr
          exact_mod_cast bva_card_primChars_le (by omega)
    rw [div_le_iff₀ hφ]
    calc bva_P x m₁ ≤ m₁.totient * (m₁ * ε) := hP
      _ ≤ m₁.totient * (N₁ * ε) := by
        gcongr
        exact_mod_cast hm₁'.2
      _ = _ := by ring
  have hlam0 : 0 ≤ (N₁ : ℝ) := Nat.cast_nonneg _
  calc _ ≤ ∑ m₁ ∈ Icc 2 N₁, (N₁ : ℝ) * ε := sum_le_sum hper
    _ = (Icc 2 N₁).card * ((N₁ : ℝ) * ε) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (N₁ : ℝ) * ((N₁ : ℝ) * ε) := by
        gcongr
        simp only [Nat.card_Icc]
        exact_mod_cast (by omega : N₁ + 1 - 2 ≤ N₁)
    _ ≤ lam * (lam * ε) := by
        have : 0 ≤ lam := hlam0.trans hN₁
        gcongr
    _ = _ := by ring

private theorem bva_block {x lam C K : ℝ} (hx : 4 ≤ x) (hlam : 2 ≤ lam) (hlam4 : lam ^ 4 ≤ x)
    (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hcore : ∀ U : ℝ, 2 ≤ U → U ^ 2 ≤ x → ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ x →
      ∑ m ∈ Icc 1 Q, ((m : ℝ) / m.totient) * bva_P x m
        ≤ C * K * (x + Q * x / √U + (Q : ℝ) ^ 2 * √x + U ^ 2 * (Q : ℝ) ^ ((5 : ℝ) / 2)))
    {M : ℕ} (hM1 : lam / 2 ≤ M) (hMs : (M : ℝ) * lam ^ 3 ≤ √x) :
    (1 / (M : ℝ)) * ∑ m ∈ Icc 1 (2 * M), ((m : ℝ) / m.totient) * bva_P x m ≤
      16 * C * K * x / lam := by
  have hMpos : (1 : ℝ) ≤ M := by linarith
  have hM0 : (0 : ℝ) < M := by linarith
  have hM1' : 1 ≤ M := by exact_mod_cast hMpos
  set s := √x with hs_def
  have hs0 : 0 ≤ s := Real.sqrt_nonneg x
  have hss : s * s = x := Real.mul_self_sqrt (by linarith)
  have hs2 : 2 ≤ s := by
    rw [hs_def, show (2 : ℝ) = √4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hx
  have hlam1 : 1 ≤ lam := by linarith
  have hl3 : lam ≤ lam ^ 3 := le_self_pow₀ hlam1 (by norm_num)
  have hMl : (M : ℝ) * lam ≤ s := le_trans (by gcongr) hMs
  have hQx : ((2 * M : ℕ) : ℝ) ≤ x := by
    push_cast
    have : (M : ℝ) ≤ s := by nlinarith
    nlinarith
  have hU2 : (2 : ℝ) ≤ lam ^ 2 := by nlinarith
  have hU4 : (lam ^ 2) ^ 2 ≤ x := by rw [← pow_mul]; exact hlam4
  have hcb := hcore (lam ^ 2) hU2 hU4 (2 * M) (by omega) hQx
  rw [Real.sqrt_sq (by linarith)] at hcb
  have hQ1 : (1 : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by push_cast; linarith
  have h52 : ((2 * M : ℕ) : ℝ) ^ ((5 : ℝ) / 2) ≤ ((2 * M : ℕ) : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
  set X := x + ((2 * M : ℕ) : ℝ) * x / lam + ((2 * M : ℕ) : ℝ) ^ 2 * s +
    (lam ^ 2) ^ 2 * ((2 * M : ℕ) : ℝ) ^ ((5 : ℝ) / 2) with hX
  have hlam0 : 0 < lam := by linarith
  have hXb : X * lam ≤ 16 * x * M := by
    have e1 : x * lam ≤ 2 * x * M := by nlinarith
    have e2 : ((2 * M : ℕ) : ℝ) * x / lam * lam = 2 * M * x := by
      push_cast; field_simp
    have e3 : ((2 * M : ℕ) : ℝ) ^ 2 * s * lam ≤ 4 * x * M := by
      push_cast
      have : (M : ℝ) * lam * s ≤ s * s := by nlinarith
      nlinarith
    have e4 : (lam ^ 2) ^ 2 * ((2 * M : ℕ) : ℝ) ^ ((5 : ℝ) / 2) * lam ≤ 8 * x * M := by
      have h1 : (lam ^ 2) ^ 2 * ((2 * M : ℕ) : ℝ) ^ ((5 : ℝ) / 2) * lam ≤
          (lam ^ 2) ^ 2 * ((2 * M : ℕ) : ℝ) ^ 3 * lam := by gcongr
      have h2 : ((M : ℝ) * lam ^ 3) ^ 2 ≤ s * s := by
        have : 0 ≤ (M : ℝ) * lam ^ 3 := by positivity
        nlinarith
      have h3 : lam ^ 5 ≤ lam ^ 6 := pow_le_pow_right₀ hlam1 (by norm_num)
      have h4 : (lam ^ 2) ^ 2 * ((2 * M : ℕ) : ℝ) ^ 3 * lam = 8 * M * (lam ^ 5 * M ^ 2) := by
        push_cast; ring
      have h5 : lam ^ 5 * (M : ℝ) ^ 2 ≤ x := by
        calc lam ^ 5 * (M : ℝ) ^ 2 ≤ lam ^ 6 * M ^ 2 := by gcongr
          _ = ((M : ℝ) * lam ^ 3) ^ 2 := by ring
          _ ≤ s * s := h2
          _ = x := hss
      calc _ ≤ _ := h1
        _ = 8 * M * (lam ^ 5 * M ^ 2) := h4
        _ ≤ 8 * M * x := by gcongr
        _ = _ := by ring
    have : X * lam = x * lam + ((2 * M : ℕ) : ℝ) * x / lam * lam +
        ((2 * M : ℕ) : ℝ) ^ 2 * s * lam +
        (lam ^ 2) ^ 2 * ((2 * M : ℕ) : ℝ) ^ ((5 : ℝ) / 2) * lam := by rw [hX]; ring
    rw [this, e2]
    linarith
  have hX' : X ≤ 16 * x * M / lam := by rw [le_div_iff₀ hlam0]; exact hXb
  calc (1 / (M : ℝ)) * ∑ m ∈ Icc 1 (2 * M), ((m : ℝ) / m.totient) * bva_P x m
      ≤ (1 / (M : ℝ)) * (C * K * X) := by
        gcongr
    _ ≤ (1 / (M : ℝ)) * (C * K * (16 * x * M / lam)) := by gcongr
    _ = _ := by field_simp

private theorem bva_large {x L lam C K : ℝ} (hx : 4 ≤ x) (hL : L = Real.log x) (hL1 : 1 ≤ L)
    (hlam : 2 ≤ lam) (hlam4 : lam ^ 4 ≤ x) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hcore : ∀ U : ℝ, 2 ≤ U → U ^ 2 ≤ x → ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ x →
      ∑ m ∈ Icc 1 Q, ((m : ℝ) / m.totient) * bva_P x m
        ≤ C * K * (x + Q * x / √U + (Q : ℝ) ^ 2 * √x + U ^ 2 * (Q : ℝ) ^ ((5 : ℝ) / 2)))
    {N₁ N : ℕ} (hN₁lo : lam / 2 ≤ N₁) (hN₁hi : (N₁ : ℝ) ≤ lam)
    (hN : (N : ℝ) * lam ^ 4 ≤ √x) :
    ∑ m ∈ Ioc N₁ N, bva_P x m / m.totient ≤ 3 * L * (16 * C * K * x / lam) := by
  have hlam0 : 0 < lam := by linarith
  have hRHS : 0 ≤ 3 * L * (16 * C * K * x / lam) := by
    have : 0 ≤ x := by linarith
    positivity
  rcases le_or_gt N N₁ with hNN | hNN
  · rw [Ioc_eq_empty_of_le hNN, sum_empty]; exact hRHS
  have hN₁1 : 1 ≤ N₁ := by
    have : (1 : ℝ) ≤ N₁ := by linarith
    exact_mod_cast this
  have hNJ : N ≤ N₁ * 2 ^ (Nat.log 2 N + 1) := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
    calc N ≤ 2 ^ (Nat.log 2 N + 1) := this.le
      _ ≤ N₁ * 2 ^ (Nat.log 2 N + 1) := Nat.le_mul_of_pos_left _ (by omega)
  set f : ℕ → ℝ := fun m => ((m : ℝ) / m.totient) * bva_P x m with hf_def
  have hf : ∀ m, 0 ≤ f m := fun m => mul_nonneg (by positivity) (bva_P_nonneg x m)
  have heq : ∑ m ∈ Ioc N₁ N, bva_P x m / m.totient = ∑ m ∈ Ioc N₁ N, f m / m := by
    refine sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := by have := (mem_Ioc.mp hm).1; omega
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    simp only [hf_def]
    field_simp
  rw [heq]
  refine (bva_dyadic f hf hN₁1 hNJ).trans ?_
  have hblock : ∀ j ∈ range (Nat.log 2 N + 1), (1 / ((N₁ * 2 ^ j : ℕ) : ℝ)) *
      ∑ m ∈ Icc 1 (N₁ * 2 ^ (j + 1)), f m ≤ 16 * C * K * x / lam := by
    intro j hj
    have hjN : 2 ^ j ≤ N := by
      have : j ≤ Nat.log 2 N := by rw [mem_range] at hj; omega
      exact (Nat.pow_le_pow_right (by norm_num) this).trans (Nat.pow_log_le_self 2 (by omega))
    have h2 : N₁ * 2 ^ (j + 1) = 2 * (N₁ * 2 ^ j) := by ring
    rw [h2]
    refine bva_block hx hlam hlam4 hC hK hcore ?_ ?_
    · calc lam / 2 ≤ N₁ := hN₁lo
        _ ≤ ((N₁ * 2 ^ j : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_mul_of_pos_right _ (by positivity)
    · have hM : ((N₁ * 2 ^ j : ℕ) : ℝ) ≤ lam * N := by
        push_cast
        have : ((2 : ℝ) ^ j) ≤ N := by exact_mod_cast hjN
        gcongr
      calc ((N₁ * 2 ^ j : ℕ) : ℝ) * lam ^ 3 ≤ lam * N * lam ^ 3 := by gcongr
        _ = N * lam ^ 4 := by ring
        _ ≤ √x := hN
  have hJ : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 3 * L := by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have h1 := bva_natlog_le hN1
    rw [Nat.floor_natCast] at h1
    have hs : (N : ℝ) ≤ x := by
      have hl4 : (1 : ℝ) ≤ lam ^ 4 := one_le_pow₀ (by linarith)
      have hsx : √x ≤ x := by
        have h1x : 1 ≤ x := by linarith
        calc √x ≤ √x * √x := le_mul_of_one_le_right (Real.sqrt_nonneg x)
                (Real.one_le_sqrt.mpr h1x)
          _ = x := Real.mul_self_sqrt (by linarith)
      nlinarith
    have h2 : Real.log N ≤ L := hL ▸ Real.log_le_log (by linarith) hs
    push_cast
    linarith
  calc ∑ j ∈ range (Nat.log 2 N + 1), _ ≤ ∑ j ∈ range (Nat.log 2 N + 1), 16 * C * K * x / lam :=
        sum_le_sum hblock
    _ = ((Nat.log 2 N + 1 : ℕ) : ℝ) * (16 * C * K * x / lam) := by
        rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ _ := by
        have : 0 ≤ 16 * C * K * x / lam := by
          have : 0 ≤ x := by linarith
          positivity
        gcongr

private theorem bva_assemble (a : ℤ) {x L lam LA LK C K ε : ℝ}
    (hx : 4 ≤ x) (hL : L = Real.log x) (hL3 : 3 ≤ L)
    (hLA : 1 ≤ LA) (hLK : 1 ≤ LK) (hlam : lam = LA * LK * L ^ 3)
    (hlam4 : lam ^ 4 ≤ x) (hC : 0 ≤ C)
    (hε : 0 ≤ ε) (hdec : lam ^ 2 * L ^ 2 * LA * ε ≤ K * x)
    (hcore : ∀ U : ℝ, 2 ≤ U → U ^ 2 ≤ x → ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ x →
      ∑ m ∈ Icc 1 Q, ((m : ℝ) / m.totient) * bva_P x m
        ≤ C * LK * (x + Q * x / √U + (Q : ℝ) ^ 2 * √x + U ^ 2 * (Q : ℝ) ^ ((5 : ℝ) / 2)))
    (hSW : ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ lam → ∀ r : ZMod q, IsUnit r →
      |PerronKernel.firstMean (ArithmeticFunction.vonMangoldt.residueClass r) x -
        x / (2 * q.totient)| ≤ ε) :
    ∑ m ∈ (Icc 1 ⌊√x / lam ^ 4⌋₊).filter (fun m : ℕ => Nat.Coprime m a.natAbs), |rem a x m|
      ≤ (8 + 16 * K + 384 * C) * x / LA := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hLA0 : 0 < LA := by linarith
  have hL27 : 27 ≤ L ^ 3 := by nlinarith
  have hALK : 1 ≤ LA * LK := one_le_mul_of_one_le_of_one_le hLA hLK
  have hlam27 : 27 ≤ lam := by rw [hlam]; nlinarith
  have hlam1 : 1 ≤ lam := by linarith
  have hlam0 : 0 < lam := by linarith
  have hF1 : L ^ 2 * LA ≤ lam := by
    rw [hlam]
    have : L ^ 2 * LA * 1 ≤ L ^ 2 * LA * (LK * L) := by
      gcongr; nlinarith
    nlinarith
  have hl4 : lam ≤ lam ^ 4 := le_self_pow₀ hlam1 (by norm_num)
  set s := √x with hs_def
  have hss : s * s = x := Real.mul_self_sqrt hx0.le
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr hx1
  have hsx : s ≤ x := by nlinarith
  set N := ⌊s / lam ^ 4⌋₊ with hN_def
  have hN : (N : ℝ) * lam ^ 4 ≤ s := by
    have := Nat.floor_le (div_nonneg (by linarith : 0 ≤ s) (by positivity : 0 ≤ lam ^ 4))
    rwa [le_div_iff₀ (by positivity)] at this
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hNs : (N : ℝ) ≤ s := by nlinarith
  have hNx : (N : ℝ) ≤ x := hNs.trans hsx
  have hlogN : Real.log N ≤ L := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]; linarith
    · rw [hL]; exact Real.log_le_log (by exact_mod_cast hpos) hNx
  set N₁ := ⌊lam⌋₊ with hN₁_def
  have hN₁hi : (N₁ : ℝ) ≤ lam := Nat.floor_le hlam0.le
  have hN₁lo : lam / 2 ≤ N₁ := by have := Nat.lt_floor_add_one lam; linarith
  -- abbreviations
  set ppE := bva_ppE x
  set SW := bva_SWerr x
  set H := ∑ k ∈ Icc 1 N, 1 / (k.totient : ℝ)
  set T : ℕ → ℝ := fun m => ∑ m₁ ∈ m.divisors.filter (· ≠ 1), bva_P x m₁ with hT_def
  have hH0 : 0 ≤ H := sum_nonneg fun k _ => by positivity
  -- step 1: per-modulus bound
  have hstep1 : ∑ m ∈ (Icc 1 N).filter (fun m : ℕ => Nat.Coprime m a.natAbs), |rem a x m| ≤
      ∑ m ∈ Icc 1 N, (ppE + (SW + T m) / m.totient + (m + 1) * bva_E x m) := by
    have hnn : ∀ m ∈ Icc 1 N, 0 ≤ ppE + (SW + T m) / m.totient + (m + 1) * bva_E x m := by
      intro m _
      have h1 : 0 ≤ ppE := sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
      have h2 : 0 ≤ SW := norm_nonneg _
      have h3 : 0 ≤ T m := sum_nonneg fun _ _ => bva_P_nonneg x _
      have h4 := bva_E_nonneg x m
      positivity
    calc _ ≤ ∑ m ∈ (Icc 1 N).filter (fun m : ℕ => Nat.Coprime m a.natAbs),
          (ppE + (SW + T m) / m.totient + (m + 1) * bva_E x m) := by
          refine sum_le_sum fun m hm => ?_
          have hm1 := (mem_Icc.mp (mem_filter.mp hm).1).1
          exact bva_per_m hx0 (by omega) (mem_filter.mp hm).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m hm _ => hnn m hm
  have hsplit : ∑ m ∈ Icc 1 N, (ppE + (SW + T m) / m.totient + (m + 1) * bva_E x m) =
      N * ppE + SW * H + ∑ m ∈ Icc 1 N, T m / m.totient +
        ∑ m ∈ Icc 1 N, (m + 1) * bva_E x m := by
    have : ∀ m ∈ Icc 1 N, (ppE + (SW + T m) / m.totient + (m + 1) * bva_E x m) =
        ppE + SW * (1 / (m.totient : ℝ)) + T m / m.totient + (m + 1) * bva_E x m :=
      fun m _ => by ring
    rw [sum_congr rfl this, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const,
      ← mul_sum, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  -- bounds
  have hppE : ppE ≤ 4 * s * L ^ 2 := by
    have h1 := bva_ppE_le hx1
    have h2 := bva_natlog_le hx1
    have h3 : (Nat.sqrt ⌊x⌋₊ : ℝ) ≤ s :=
      Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_le_sqrt (Nat.floor_le hx0.le))
    have h4 : (0 : ℝ) ≤ Nat.log 2 ⌊x⌋₊ := Nat.cast_nonneg _
    rw [← hL] at h1 h2
    calc ppE ≤ ((Nat.sqrt ⌊x⌋₊ : ℝ) + 1) * (Nat.log 2 ⌊x⌋₊ : ℝ) * L := h1
      _ ≤ (s + s) * (2 * L) * L := by gcongr
      _ = 4 * s * L ^ 2 := by ring
  have hNl : (N : ℝ) * lam ≤ s := le_trans (by gcongr) hN
  have hB1 : N * ppE ≤ 4 * x / LA := by
    have : N * ppE * LA ≤ 4 * x :=
      calc N * ppE * LA ≤ N * (4 * s * L ^ 2) * LA := by gcongr
        _ = 4 * s * (N * (L ^ 2 * LA)) := by ring
        _ ≤ 4 * s * (N * lam) := by gcongr
        _ ≤ 4 * s * s := by gcongr
        _ = 4 * x := by rw [mul_assoc, hss]
    rw [le_div_iff₀ hLA0]; exact this
  have hSWb : SW ≤ ε := by
    have h := hSW 1 (by push_cast; linarith) 0 (isUnit_of_subsingleton _)
    simp only [SW, bva_SWerr, bva_SW, Nat.totient_one, Nat.cast_one, mul_one] at h ⊢
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact h
  have hHb : H ≤ 8 * L ^ 2 := by
    have := bva_H_le N
    have h1 : 0 ≤ Real.log N := by
      rcases Nat.eq_zero_or_pos N with h0 | hpos
      · rw [h0, Nat.cast_zero, Real.log_zero]
      · exact Real.log_nonneg (by exact_mod_cast hpos)
    calc H ≤ 2 * (1 + Real.log N) ^ 2 := this
      _ ≤ 2 * (2 * L) ^ 2 := by gcongr; linarith
      _ = 8 * L ^ 2 := by ring
  have hsmall := bva_small_total hN₁hi hε hSW
  have hlarge := bva_large hx hL hL1 (by linarith) hlam4 hC (by linarith) hcore hN₁lo hN₁hi hN
  have hB3 : ∑ m ∈ Icc 1 N, T m / m.totient ≤
      H * (lam ^ 2 * ε + 3 * L * (16 * C * LK * x / lam)) := by
    refine (bva_swap (bva_P x) (bva_P_nonneg x) N).trans ?_
    gcongr
    have hfn : ∀ m, 0 ≤ bva_P x m / m.totient := fun m =>
      div_nonneg (bva_P_nonneg x m) (Nat.cast_nonneg _)
    rw [← sum_filter_add_sum_filter_not (Icc 2 N) (· ≤ N₁)]
    gcongr
    · refine (sum_le_sum_of_subset_of_nonneg ?_ fun m _ _ => hfn m).trans hsmall
      intro m hm
      simp only [mem_filter, mem_Icc] at hm ⊢
      omega
    · refine (sum_le_sum_of_subset_of_nonneg ?_ fun m _ _ => hfn m).trans hlarge
      intro m hm
      simp only [mem_filter, mem_Icc, mem_Ioc] at hm ⊢
      omega
  have hB4 : ∑ m ∈ Icc 1 N, (m + 1) * bva_E x m ≤ 4 * x / LA := by
    have hper : ∀ m ∈ Icc 1 N, ((m : ℝ) + 1) * bva_E x m ≤ 2 * N * (2 * L ^ 2) := by
      intro m hm
      have hm' := mem_Icc.mp hm
      have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm'.1
      have hmN : (m : ℝ) ≤ N := by exact_mod_cast hm'.2
      have hE := bva_E_le x (show m ≠ 0 by omega)
      have h2 := bva_natlog_le hx1
      rw [← hL] at h2
      have hlogm : Real.log m ≤ L := by
        rw [hL]; exact Real.log_le_log (by linarith) (hmN.trans hNx)
      have hlogm0 : 0 ≤ Real.log m := Real.log_nonneg hmR
      have hE2 : bva_E x m ≤ 2 * L ^ 2 := by
        calc bva_E x m ≤ Real.log m * (Nat.log 2 ⌊x⌋₊ : ℝ) := hE
          _ ≤ L * (2 * L) := by gcongr
          _ = 2 * L ^ 2 := by ring
      have hE0 := bva_E_nonneg x m
      have : (m : ℝ) + 1 ≤ 2 * N := by linarith
      exact mul_le_mul this hE2 hE0 (by positivity)
    have h1 : ∑ m ∈ Icc 1 N, ((m : ℝ) + 1) * bva_E x m ≤ N * (2 * N * (2 * L ^ 2)) := by
      calc _ ≤ ∑ m ∈ Icc 1 N, 2 * (N : ℝ) * (2 * L ^ 2) := sum_le_sum hper
        _ = _ := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
    rw [le_div_iff₀ hLA0]
    calc (∑ m ∈ Icc 1 N, ((m : ℝ) + 1) * bva_E x m) * LA
        ≤ N * (2 * N * (2 * L ^ 2)) * LA := by gcongr
      _ = 4 * N * (N * (L ^ 2 * LA)) := by ring
      _ ≤ 4 * N * (N * lam) := by gcongr
      _ ≤ 4 * s * s := by gcongr
      _ = 4 * x := by rw [mul_assoc, hss]
  -- final combination
  have hdec' : L ^ 2 * lam ^ 2 * ε ≤ K * x / LA := by
    rw [le_div_iff₀ hLA0]
    calc L ^ 2 * lam ^ 2 * ε * LA = lam ^ 2 * L ^ 2 * LA * ε := by ring
      _ ≤ K * x := hdec
  have hlarge_eq : 8 * L ^ 2 * (3 * L * (16 * C * LK * x / lam)) = 384 * C * x / LA := by
    rw [hlam]
    have hLK0 : LK ≠ 0 := by positivity
    field_simp
    ring
  have hmid : SW * H + ∑ m ∈ Icc 1 N, T m / m.totient ≤
      16 * K * x / LA + 384 * C * x / LA := by
    have hX : 0 ≤ lam ^ 2 * ε + 3 * L * (16 * C * LK * x / lam) := by positivity
    have e1 : SW * H ≤ ε * (8 * L ^ 2) := by
      have : 0 ≤ SW := norm_nonneg _
      exact mul_le_mul hSWb hHb hH0 hε
    have e2 : H * (lam ^ 2 * ε + 3 * L * (16 * C * LK * x / lam)) ≤
        8 * L ^ 2 * (lam ^ 2 * ε + 3 * L * (16 * C * LK * x / lam)) := by gcongr
    have e3 : ε * (8 * L ^ 2) ≤ 8 * L ^ 2 * lam ^ 2 * ε := by
      have : 1 ≤ lam ^ 2 := one_le_pow₀ hlam1
      calc ε * (8 * L ^ 2) = (8 * L ^ 2 * ε) * 1 := by ring
        _ ≤ (8 * L ^ 2 * ε) * lam ^ 2 := by gcongr
        _ = _ := by ring
    have e4 : 8 * L ^ 2 * (lam ^ 2 * ε + 3 * L * (16 * C * LK * x / lam)) =
        8 * (L ^ 2 * lam ^ 2 * ε) + 8 * L ^ 2 * (3 * L * (16 * C * LK * x / lam)) := by ring
    rw [hlarge_eq] at e4
    have e5 : 16 * K * x / LA = 16 * (K * x / LA) := by ring
    linarith only [e1, e2, e3, e4, e5, hdec', hB3]
  calc _ ≤ _ := hstep1
    _ = _ := hsplit
    _ ≤ 4 * x / LA + (16 * K * x / LA + 384 * C * x / LA) + 4 * x / LA := by
        linarith only [hB1, hmid, hB4]
    _ = _ := by ring

private theorem bva_decay {b : ℝ} (hb : 0 < b) (R : ℝ) :
    ∀ᶠ x : ℝ in atTop, Real.log x ^ R * exp (-b * √(Real.log x)) ≤ 1 := by
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * R) b hb
  have h2 : Tendsto (fun x : ℝ => √(Real.log x)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_log_atTop
  filter_upwards [(h1.comp h2).eventually (ge_mem_nhds one_pos), eventually_ge_atTop 1]
    with x hx hx1
  simp only [Function.comp] at hx
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx1
  have : √(Real.log x) ^ (2 * R) = Real.log x ^ R := by
    rw [Real.rpow_mul (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt hL]
  rwa [this] at hx

private theorem bva_logpow_le (r : ℝ) : ∀ᶠ x : ℝ in atTop, Real.log x ^ r ≤ x := by
  have h := (isLittleO_log_rpow_rpow_atTop r one_pos).bound one_pos
  filter_upwards [h, eventually_ge_atTop 1] with x hx hx1
  simp only [Real.rpow_one, one_mul, Real.norm_eq_abs] at hx
  rwa [abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1) _),
    abs_of_nonneg (by linarith)] at hx

private theorem bv_fixed (a : ℤ) (A : ℝ) (hA : 0 < A) :
    ∃ B C : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop,
      ∑ m ∈ (Icc 1 ⌊√x / Real.log x ^ B⌋₊).filter (fun m : ℕ => Nat.Coprime m a.natAbs),
        |rem a x m| ≤ C * x / Real.log x ^ A := by
  obtain ⟨C₀, K₀, hcore⟩ := core_bound
  set G : ℝ := A + |K₀| + 3 with hG
  have hG0 : 0 < G := by positivity
  obtain ⟨b, K, hb, -, hK, hSW⟩ := ArithmeticFunction.vonMangoldt.exists_firstMean_error hG0
  refine ⟨4 * G, 8 + 16 * K + 384 * |C₀|, by positivity, ?_⟩
  filter_upwards [hcore, hSW, bva_decay hb (2 * G + 2 + A), bva_logpow_le (4 * G),
    tendsto_log_atTop.eventually_ge_atTop 3, eventually_ge_atTop 4]
    with x hc hs hd hp hL3 hx4
  set L := Real.log x with hL
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  set lam := L ^ G with hlam_def
  have hLA : 1 ≤ L ^ A := Real.one_le_rpow hL1 hA.le
  have hLK : 1 ≤ L ^ |K₀| := Real.one_le_rpow hL1 (abs_nonneg _)
  have hlam : lam = L ^ A * L ^ |K₀| * L ^ 3 := by
    rw [hlam_def, hG, Real.rpow_add hL0, Real.rpow_add hL0]
    norm_cast
  have h4G : L ^ (4 * G) = lam ^ 4 := by
    rw [hlam_def, mul_comm, Real.rpow_mul hL0.le]; norm_cast
  have hdecG : L ^ (2 * G + 2 + A) = lam ^ 2 * L ^ 2 * L ^ A := by
    rw [Real.rpow_add hL0, Real.rpow_add hL0, mul_comm 2 G, Real.rpow_mul hL0.le]; norm_cast
  rw [h4G]
  have hε : 0 ≤ K * x * exp (-b * √L) := by
    have : 0 ≤ x := by linarith
    positivity
  refine bva_assemble a hx4 rfl hL3 hLA hLK hlam (h4G ▸ hp) (abs_nonneg C₀) hε ?_ ?_ ?_
  · rw [hdecG] at hd
    have hKx : 0 ≤ K * x := by
      have : 0 ≤ x := by linarith
      positivity
    calc lam ^ 2 * L ^ 2 * L ^ A * (K * x * exp (-b * √L))
        = K * x * (lam ^ 2 * L ^ 2 * L ^ A * exp (-b * √L)) := by ring
      _ ≤ K * x * 1 := by gcongr
      _ = K * x := mul_one _
  · intro U hU hUx Q hQ hQx
    refine (hc U hU hUx Q hQ hQx).trans ?_
    have hU0 : 0 ≤ U := by linarith
    have hx0 : 0 ≤ x := by linarith
    have hX : 0 ≤ x + Q * x / √U + (Q : ℝ) ^ 2 * √x + U ^ 2 * (Q : ℝ) ^ ((5 : ℝ) / 2) := by
      positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self _)
      (Real.rpow_le_rpow_of_exponent_le hL1 (le_abs_self _)) (by positivity) (abs_nonneg _)) hX
  · intro q _ hq r hr
    exact hs hq r hr

end BombieriVinogradov

section SelbergSieve

open Real Finset Filter


section

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

private theorem sel_mem_S {a : ℤ} {y : ℝ} {q : ℕ} (hq : q ∈ sievePrimes a y) :
    q.Prime ∧ ¬ (q : ℤ) ∣ a := by
  simp only [sievePrimes, mem_filter] at hq
  exact ⟨hq.2.1, hq.2.2.1⟩

private theorem sel_three_le {a : ℤ} (ha : Even a) {y : ℝ} {q : ℕ} (hq : q ∈ sievePrimes a y) :
    3 ≤ q := by
  obtain ⟨hp, hna⟩ := sel_mem_S hq
  have h2 := hp.two_le
  by_contra h
  have : q = 2 := by omega
  subst this
  exact hna (by exact_mod_cast even_iff_two_dvd.mp ha)

private theorem sel_P_primeFactors (a : ℤ) (y : ℝ) : (Pz a y).primeFactors = sievePrimes a y :=
  Nat.primeFactors_prod (fun _ hp => (sel_mem_S hp).1)

private theorem sel_P_squarefree (a : ℤ) (y : ℝ) : Squarefree (Pz a y) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
    fun p hp => (sel_mem_S hp).1.squarefree
  simp only [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (sel_mem_S hp).1 (sel_mem_S hq).1).mpr hpq

private theorem sel_P_ne_zero (a : ℤ) (y : ℝ) : Pz a y ≠ 0 := (sel_P_squarefree a y).ne_zero

private theorem sel_prime_dvd_P {a : ℤ} {y : ℝ} {q : ℕ} (hq : q.Prime) (h : q ∣ Pz a y) :
    q ∈ sievePrimes a y := by
  rw [← sel_P_primeFactors]
  exact Nat.mem_primeFactors.mpr ⟨hq, h, sel_P_ne_zero a y⟩

private theorem sel_three_le_of_dvd {a : ℤ} (ha : Even a) {y : ℝ} {d p : ℕ} (hd : d ∣ Pz a y)
    (hp : p ∈ d.primeFactors) : 3 ≤ p :=
  sel_three_le ha (sel_prime_dvd_P (Nat.prime_of_mem_primeFactors hp)
    ((Nat.dvd_of_mem_primeFactors hp).trans hd))

/-- `ν(d) = 1/φ(d)`. -/
private def sel_nu : ArithmeticFunction ℝ := ⟨fun d => ((d.totient : ℝ))⁻¹, by simp⟩

private theorem sel_nu_apply (d : ℕ) : sel_nu d = ((d.totient : ℝ))⁻¹ := rfl

private theorem sel_nu_mult : sel_nu.IsMultiplicative := by
  refine ⟨by simp [sel_nu_apply], fun {m n} hmn => ?_⟩
  simp [sel_nu_apply, Nat.totient_mul hmn, mul_comm]

private theorem sel_totient_prime_cast {p : ℕ} (hp : p.Prime) : ((p.totient : ℕ) : ℝ) = (p : ℝ) -
    1 := by
  rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]

/-- The sieve problem used only for its quadratic-form identities. -/
private def sel_sieve (a : ℤ) (ha : Even a) (y : ℝ) : BoundingSieve where
  support := ∅
  prodPrimes := Pz a y
  prodPrimes_squarefree := sel_P_squarefree a y
  weights := fun _ => 0
  weights_nonneg := fun _ => le_rfl
  totalMass := 0
  nu := sel_nu
  nu_mult := sel_nu_mult
  nu_pos_of_prime := fun p hp _ => by
    rw [sel_nu_apply, inv_pos]; exact_mod_cast Nat.totient_pos.mpr hp.pos
  nu_lt_one_of_prime := fun p hp hpP => by
    have h3 := sel_three_le ha (sel_prime_dvd_P hp hpP)
    have h3' : (3 : ℝ) ≤ p := by exact_mod_cast h3
    rw [sel_nu_apply, sel_totient_prime_cast hp]
    rw [inv_lt_one_iff₀]; right; linarith

private theorem sel_hf_prime {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) :
    sel_nu p * (1 - sel_nu p)⁻¹ = 1 / ((p : ℝ) - 2) := by
  have h3' : (3 : ℝ) ≤ p := by exact_mod_cast h3
  rw [sel_nu_apply, sel_totient_prime_cast hp]
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
  have h4 : 1 - ((p : ℝ) - 1)⁻¹ = ((p : ℝ) - 2) / ((p : ℝ) - 1) := by field_simp; ring
  rw [h4, inv_div]; field_simp

private theorem sel_selbergTerms {a : ℤ} (ha : Even a) {y : ℝ} {l : ℕ} (hl : l ∣ Pz a y) :
    (sel_sieve a ha y).selbergTerms l = hf l := by
  rw [BoundingSieve.selbergTerms_apply, ← BoundingSieve.prod_primeFactors_nu hl, hf,
    ← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  exact sel_hf_prime (Nat.prime_of_mem_primeFactors hp) (sel_three_le_of_dvd ha hl hp)

private theorem sel_diag {a : ℤ} (ha : Even a) (y : ℝ) (w : ℕ → ℝ) :
    ∑ d1 ∈ (Pz a y).divisors, ∑ d2 ∈ (Pz a y).divisors, w d1 * w d2 * sel_nu (d1.lcm d2) =
      ∑ l ∈ (Pz a y).divisors, (hf l)⁻¹ *
        (∑ d ∈ (Pz a y).divisors, if l ∣ d then sel_nu d * w d else 0) ^ 2 := by
  have h1 := BoundingSieve.mainSum_lambdaSquared_eq_sum_sum_mul (s := sel_sieve a ha y) w
  have h2 := BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq (s := sel_sieve a ha y) w
  rw [h1] at h2
  have e1 : ∀ d1 ∈ (Pz a y).divisors, ∀ d2 ∈ (Pz a y).divisors,
      w d1 * w d2 * sel_nu (d1.lcm d2) =
        sel_nu d1 * w d1 * sel_nu d2 * w d2 * (sel_nu (d1.gcd d2))⁻¹ := by
    intro d1 hd1 d2 hd2
    have hg : sel_nu (d1.gcd d2) ≠ 0 := by
      refine inv_ne_zero (Nat.cast_ne_zero.mpr ?_)
      rw [Ne, Nat.totient_eq_zero]
      exact Nat.gcd_ne_zero_left (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd1))
    rw [sel_nu_mult.map_lcm hg]; ring
  have e2 : ∀ l ∈ (Pz a y).divisors, (hf l)⁻¹ *
        (∑ d ∈ (Pz a y).divisors, if l ∣ d then sel_nu d * w d else 0) ^ 2 =
      ((sel_sieve a ha y).selbergTerms l)⁻¹ *
        (∑ d ∈ (sel_sieve a ha y).prodPrimes.divisors,
          if l ∣ d then (sel_sieve a ha y).nu d * w d else 0) ^ 2 := by
    intro l hl
    rw [sel_selbergTerms ha (Nat.dvd_of_mem_divisors hl)]
    rfl
  rw [sum_congr rfl fun d1 hd1 => sum_congr rfl fun d2 hd2 => e1 d1 hd1 d2 hd2,
    sum_congr rfl e2]
  exact h2

private theorem sel_moeb {e : ℕ} (l : ℕ) (he : Squarefree e) :
    ∑ d ∈ e.divisors with l ∣ d, (μ d : ℝ) = if l = e then (μ l : ℝ) else 0 := by
  by_cases hle : l ∣ e
  · obtain ⟨k, rfl⟩ := hle
    have he0 : l * k ≠ 0 := he.ne_zero
    have hl0 : l ≠ 0 := left_ne_zero_of_mul he0
    have hk0 : k ≠ 0 := right_ne_zero_of_mul he0
    have hcop : Nat.Coprime l k := Nat.coprime_of_squarefree_mul he
    have himg : (l * k).divisors.filter (l ∣ ·) = k.divisors.image (l * ·) := by
      ext d
      simp only [mem_filter, Nat.mem_divisors, mem_image]
      constructor
      · rintro ⟨⟨hd, -⟩, j, rfl⟩
        exact ⟨j, ⟨Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hl0) hd, hk0⟩, rfl⟩
      · rintro ⟨j, ⟨hj, -⟩, rfl⟩
        exact ⟨⟨Nat.mul_dvd_mul_left l hj, he0⟩, dvd_mul_right l j⟩
    rw [himg, sum_image (fun i _ j _ h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hl0) h)]
    have hmul : ∀ j ∈ k.divisors, (μ (l * j) : ℝ) = μ l * μ j := fun j hj => by
      rw [isMultiplicative_moebius.map_mul_of_coprime
        (hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hj))]
      push_cast; ring
    rw [sum_congr rfl hmul, ← mul_sum]
    have hsum : ∑ j ∈ k.divisors, (μ j : ℝ) = if k = 1 then 1 else 0 := by
      have h := coe_mul_zeta_apply (f := ((μ : ArithmeticFunction ℤ) : ArithmeticFunction ℝ))
        (x := k)
      rw [coe_moebius_mul_coe_zeta, ArithmeticFunction.one_apply] at h
      rw [h]; simp
    rw [hsum]
    by_cases hk : k = 1
    · simp [hk]
    · have : l ≠ l * k := by
        intro h
        exact hk (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hl0)
          (by rw [mul_one]; exact h)).symm
      simp [hk, this]
  · have hfe : e.divisors.filter (l ∣ ·) = ∅ :=
      filter_eq_empty_iff.mpr fun d hd hld => hle (hld.trans (Nat.dvd_of_mem_divisors hd))
    have hne : l ≠ e := fun h => hle (h ▸ dvd_rfl)
    simp [hfe, hne]

/-! ### Selberg weights -/

/-- The allowed support of the weights: divisors of `P` below `ξ` (for odd `a`, even divisors
belong to `sel_D` while `hf` and `sel_lam` vanish on them). -/
private def sel_D (a : ℤ) (y ξ : ℝ) : Finset ℕ := (Pz a y).divisors.filter (fun d : ℕ => (d : ℝ) <
    ξ)

/-- Selberg's optimal weights `λ_d = μ(d) φ(d) / G · ∑_{e ∈ D, d ∣ e} h(e)`. -/
private def sel_lam (a : ℤ) (y ξ : ℝ) (d : ℕ) : ℝ :=
  (μ d : ℝ) * (d.totient : ℝ) / Gf a y ξ * ∑ e ∈ sel_D a y ξ with d ∣ e, hf e

private theorem sel_Gf_eq (a : ℤ) (y ξ : ℝ) : Gf a y ξ = ∑ d ∈ sel_D a y ξ, hf d := rfl

private theorem sel_sieve_prodPrimes {a : ℤ} (ha : Even a) (y : ℝ) :
    (sel_sieve a ha y).prodPrimes = Pz a y := rfl

private theorem sel_sieve_nu {a : ℤ} (ha : Even a) (y : ℝ) : (sel_sieve a ha y).nu = sel_nu := rfl

private theorem sel_mem_D {a : ℤ} {y ξ : ℝ} {d : ℕ} :
    d ∈ sel_D a y ξ ↔ d ∣ Pz a y ∧ (d : ℝ) < ξ := by
  simp [sel_D, sel_P_ne_zero]

private theorem sel_hf_nonneg (d : ℕ) : 0 ≤ hf d := prod_nonneg fun p hp => by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  exact div_nonneg zero_le_one (by linarith)

private theorem sel_hf_pos {a : ℤ} (ha : Even a) {y : ℝ} {d : ℕ} (hd : d ∣ Pz a y) : 0 < hf d :=
  prod_pos fun p hp => by
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast sel_three_le_of_dvd ha hd hp
    exact div_pos one_pos (by linarith)

private theorem sel_hf_one : hf 1 = 1 := by simp [hf]

private theorem sel_hf_mul {m n : ℕ} (h : Nat.Coprime m n) : hf (m * n) = hf m * hf n := by
  rw [hf, h.primeFactors_mul, prod_union h.disjoint_primeFactors]; rfl

private theorem sel_one_mem_D {a : ℤ} {y ξ : ℝ} (hξ : 1 < ξ) : 1 ∈ sel_D a y ξ :=
  sel_mem_D.mpr ⟨one_dvd _, by simpa using hξ⟩

private theorem sel_G_pos {a : ℤ} {y ξ : ℝ} (hξ : 1 < ξ) : 0 < Gf a y ξ := by
  have := single_le_sum (f := hf) (fun d _ => sel_hf_nonneg d) (sel_one_mem_D (a := a) (y := y) hξ)
  rw [sel_hf_one] at this
  rw [sel_Gf_eq]; linarith

private theorem sel_lam_one {a : ℤ} {y ξ : ℝ} (hξ : 1 < ξ) : sel_lam a y ξ 1 = 1 := by
  have hG := (sel_G_pos (a := a) (y := y) hξ).ne'
  simp only [sel_lam, moebius_apply_one, Nat.totient_one, one_dvd]
  rw [filter_true_of_mem (fun _ _ => trivial), ← sel_Gf_eq]; push_cast; field_simp

private theorem sel_lam_eq_zero {a : ℤ} {y ξ : ℝ} {d : ℕ} (hd : ¬ (d : ℝ) < ξ) : sel_lam a y ξ d =
    0 := by
  have : (sel_D a y ξ).filter (fun e => d ∣ e) = ∅ := filter_eq_empty_iff.mpr fun e he hde => by
    obtain ⟨heP, heξ⟩ := sel_mem_D.mp he
    have he0 : e ≠ 0 := ne_zero_of_dvd_ne_zero (sel_P_ne_zero a y) heP
    have : (d : ℝ) ≤ e := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero he0) hde
    exact hd (lt_of_le_of_lt this heξ)
  simp [sel_lam, this]

private theorem sel_y {a : ℤ} {y ξ : ℝ} {l : ℕ} (hl : l ∣ Pz a y) :
    ∑ d ∈ (Pz a y).divisors, (if l ∣ d then sel_nu d * sel_lam a y ξ d else 0) =
      if (l : ℝ) < ξ then (μ l : ℝ) * hf l / Gf a y ξ else 0 := by
  have hP0 := sel_P_ne_zero a y
  have hA : ∀ d ∈ (Pz a y).divisors, (if l ∣ d then sel_nu d * sel_lam a y ξ d else 0) =
      ∑ e ∈ sel_D a y ξ, (if l ∣ d ∧ d ∣ e then (μ d : ℝ) * hf e / Gf a y ξ else 0) := by
    intro d hd
    have hd0 : ((d.totient : ℕ) : ℝ) ≠ 0 := by
      rw [Nat.cast_ne_zero, Ne, Nat.totient_eq_zero]
      exact Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
    by_cases hld : l ∣ d
    · rw [ite_eq_left hld, sel_nu_apply, sel_lam, sum_filter, mul_sum, mul_sum]
      refine sum_congr rfl fun e _ => ?_
      by_cases hde : d ∣ e
      · rw [ite_eq_left hde, ite_eq_left ⟨hld, hde⟩]
        field_simp
      · rw [ite_eq_right hde, ite_eq_right (fun h => hde h.2)]; ring
    · rw [ite_eq_right hld]
      exact (sum_eq_zero fun e _ => ite_eq_right (fun h => hld h.1)).symm
  rw [sum_congr rfl hA, sum_comm]
  have hC : ∀ e ∈ sel_D a y ξ, ∑ d ∈ (Pz a y).divisors,
      (if l ∣ d ∧ d ∣ e then (μ d : ℝ) * hf e / Gf a y ξ else 0) =
        if l = e then (μ l : ℝ) * hf l / Gf a y ξ else 0 := by
    intro e he
    have heP : e ∣ Pz a y := (sel_mem_D.mp he).1
    have he0 : e ≠ 0 := ne_zero_of_dvd_ne_zero hP0 heP
    rw [← sum_filter]
    have hfilt : (Pz a y).divisors.filter (fun d => l ∣ d ∧ d ∣ e) =
        e.divisors.filter (fun d => l ∣ d) := by
      ext d
      simp only [mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨-, h1, h2⟩; exact ⟨⟨h2, he0⟩, h1⟩
      · rintro ⟨⟨h2, -⟩, h1⟩; exact ⟨⟨h2.trans heP, hP0⟩, h1, h2⟩
    rw [hfilt, ← sum_div, ← sum_mul, sel_moeb l ((sel_P_squarefree a y).squarefree_of_dvd heP)]
    by_cases h : l = e
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right h, ite_eq_right h]; ring
  rw [sum_congr rfl hC, sum_ite_eq]
  by_cases hlξ : (l : ℝ) < ξ
  · rw [ite_eq_left (sel_mem_D.mpr ⟨hl, hlξ⟩), ite_eq_left hlξ]
  · rw [ite_eq_right (fun h => hlξ (sel_mem_D.mp h).2), ite_eq_right hlξ]

private theorem sel_Q {a : ℤ} (ha : Even a) {y ξ : ℝ} (hξ : 1 < ξ) :
    ∑ d1 ∈ sel_D a y ξ, ∑ d2 ∈ sel_D a y ξ,
      sel_lam a y ξ d1 * sel_lam a y ξ d2 * sel_nu (d1.lcm d2) = 1 / Gf a y ξ := by
  have hG := sel_G_pos (a := a) (y := y) hξ
  have hsub : sel_D a y ξ ⊆ (Pz a y).divisors := filter_subset _ _
  have hz : ∀ d ∈ (Pz a y).divisors, d ∉ sel_D a y ξ → sel_lam a y ξ d = 0 := fun d hd hnd =>
    sel_lam_eq_zero (fun h => hnd (mem_filter.mpr ⟨hd, h⟩))
  have step1 : ∑ d1 ∈ sel_D a y ξ, ∑ d2 ∈ sel_D a y ξ,
      sel_lam a y ξ d1 * sel_lam a y ξ d2 * sel_nu (d1.lcm d2) =
      ∑ d1 ∈ (Pz a y).divisors, ∑ d2 ∈ (Pz a y).divisors,
      sel_lam a y ξ d1 * sel_lam a y ξ d2 * sel_nu (d1.lcm d2) := by
    calc _ = ∑ d1 ∈ sel_D a y ξ, ∑ d2 ∈ (Pz a y).divisors,
          sel_lam a y ξ d1 * sel_lam a y ξ d2 * sel_nu (d1.lcm d2) :=
          sum_congr rfl fun d1 _ => sum_subset hsub fun d2 hd2 hnd2 => by
            rw [hz d2 hd2 hnd2]; ring
      _ = _ := sum_subset hsub fun d1 hd1 hnd1 => by simp [hz d1 hd1 hnd1]
  rw [step1, sel_diag ha y]
  rw [sum_congr rfl fun l hl => by rw [sel_y (Nat.dvd_of_mem_divisors hl)]]
  have hterm : ∀ l ∈ (Pz a y).divisors,
      (hf l)⁻¹ * (if (l : ℝ) < ξ then (μ l : ℝ) * hf l / Gf a y ξ else 0) ^ 2 =
        if (l : ℝ) < ξ then hf l / Gf a y ξ ^ 2 else 0 := by
    intro l hl
    by_cases hlξ : (l : ℝ) < ξ
    · rw [ite_eq_left hlξ, ite_eq_left hlξ]
      have hpos := sel_hf_pos ha (Nat.dvd_of_mem_divisors hl)
      have hmu : ((μ l : ℤ) : ℝ) ^ 2 = 1 := by
        exact_mod_cast moebius_sq_eq_one_of_squarefree
          ((sel_P_squarefree a y).squarefree_of_dvd (Nat.dvd_of_mem_divisors hl))
      rw [div_pow, mul_pow, hmu]
      field_simp
    · rw [ite_eq_right hlξ, ite_eq_right hlξ]; ring
  rw [sum_congr rfl hterm, ← sum_filter, ← sum_div]
  change Gf a y ξ / Gf a y ξ ^ 2 = 1 / Gf a y ξ
  field_simp

private theorem sel_sum_div_hf {a : ℤ} (ha : Even a) {y : ℝ} {d : ℕ} (hd : d ∣ Pz a y) :
    ∑ c ∈ d.divisors, hf c = (d.totient : ℝ) * hf d := by
  have h := BoundingSieve.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv
    (s := sel_sieve a ha y) hd
  rw [sel_sieve_prodPrimes, ← sum_filter, Nat.divisors_filter_dvd_of_dvd (sel_P_ne_zero a y) hd,
    sel_sieve_nu] at h
  rw [sum_congr rfl fun c hc => (sel_selbergTerms ha ((Nat.dvd_of_mem_divisors hc).trans hd)).symm,
    h, sel_selbergTerms ha hd, sel_nu_apply, inv_inv, mul_comm]

private theorem sel_key {a : ℤ} (ha : Even a) {y ξ : ℝ} {d : ℕ} (hd : d ∣ Pz a y) :
    (d.totient : ℝ) * ∑ e ∈ sel_D a y ξ with d ∣ e, hf e ≤ Gf a y ξ := by
  have hP0 := sel_P_ne_zero a y
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hP0 hd
  have hsqP := sel_P_squarefree a y
  have hB : ∀ e ∈ (sel_D a y ξ).filter (fun e => d ∣ e), d ∣ e ∧ e ∣ Pz a y ∧ (e : ℝ) < ξ :=
    fun e he => by
      obtain ⟨he1, he2⟩ := mem_filter.mp he
      exact ⟨he2, (sel_mem_D.mp he1).1, (sel_mem_D.mp he1).2⟩
  have hcop : ∀ e ∈ (sel_D a y ξ).filter (fun e => d ∣ e), Nat.Coprime d (e / d) := fun e he =>
    Nat.coprime_of_squarefree_mul (by
      rw [Nat.mul_div_cancel' (hB e he).1]; exact hsqP.squarefree_of_dvd (hB e he).2.1)
  have hhf : ∀ e ∈ (sel_D a y ξ).filter (fun e => d ∣ e), hf e = hf d * hf (e / d) :=
    fun e he => by
      conv_lhs => rw [← Nat.mul_div_cancel' (hB e he).1]
      exact sel_hf_mul (hcop e he)
  calc (d.totient : ℝ) * ∑ e ∈ sel_D a y ξ with d ∣ e, hf e
      = ∑ c ∈ d.divisors, ∑ e ∈ sel_D a y ξ with d ∣ e, hf (c * (e / d)) := by
        rw [sum_congr rfl hhf, ← mul_sum, ← mul_assoc, ← sel_sum_div_hf ha hd, sum_mul_sum]
        refine sum_congr rfl fun c hc => sum_congr rfl fun e he => ?_
        rw [sel_hf_mul ((hcop e he).coprime_dvd_left (Nat.dvd_of_mem_divisors hc))]
    _ = ∑ x ∈ d.divisors ×ˢ (sel_D a y ξ).filter (fun e => d ∣ e), hf (x.1 * (x.2 / d)) :=
        (sum_product d.divisors ((sel_D a y ξ).filter (fun e => d ∣ e))
          (fun x => hf (x.1 * (x.2 / d)))).symm
    _ ≤ ∑ m ∈ sel_D a y ξ, hf m := by
        refine sum_le_sum_of_injOn (fun x => x.1 * (x.2 / d)) ?_ ?_ (fun _ _ => le_rfl)
          (fun m _ _ => sel_hf_nonneg m)
        · rintro ⟨c, e⟩ hx ⟨c', e'⟩ hx' hxx
          simp only [coe_product, Set.mem_prod, mem_coe, Nat.mem_divisors] at hx hx'
          simp only at hxx
          have hg : ∀ c e, c ∣ d → e ∈ (sel_D a y ξ).filter (fun e => d ∣ e) →
              Nat.gcd (c * (e / d)) d = c := fun c e hc he => by
            rw [Nat.Coprime.gcd_mul_right_cancel c (hcop e he).symm, Nat.gcd_eq_left hc]
          have hcc : c = c' := by
            rw [← hg c e hx.1.1 hx.2, ← hg c' e' hx'.1.1 hx'.2, hxx]
          subst hcc
          have hc0 : 0 < c := Nat.pos_of_dvd_of_pos hx.1.1 (Nat.pos_of_ne_zero hd0)
          have hee : e / d = e' / d := Nat.eq_of_mul_eq_mul_left hc0 hxx
          have : e = e' := by
            rw [← Nat.mul_div_cancel' (hB e hx.2).1, ← Nat.mul_div_cancel' (hB e' hx'.2).1, hee]
          rw [this]
        · intro m hm
          simp only [mem_image, mem_product, Nat.mem_divisors] at hm
          obtain ⟨⟨c, e⟩, ⟨⟨hc, -⟩, he⟩, rfl⟩ := hm
          obtain ⟨hde, heP, heξ⟩ := hB e he
          have hme : c * (e / d) ∣ e := by
            conv_rhs => rw [← Nat.mul_div_cancel' hde]
            exact Nat.mul_dvd_mul_right hc _
          have he0 : e ≠ 0 := ne_zero_of_dvd_ne_zero hP0 heP
          refine sel_mem_D.mpr ⟨hme.trans heP, lt_of_le_of_lt ?_ heξ⟩
          exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero he0) hme

private theorem sel_lam_abs_le {a : ℤ} (ha : Even a) {y ξ : ℝ} (hξ : 1 < ξ) {d : ℕ} (hd : d ∣ Pz a
    y) :
    |sel_lam a y ξ d| ≤ 1 := by
  have hG := sel_G_pos (a := a) (y := y) hξ
  have hT : 0 ≤ ∑ e ∈ sel_D a y ξ with d ∣ e, hf e := sum_nonneg fun e _ => sel_hf_nonneg e
  have hmu : |((μ d : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
  have hk := sel_key (ξ := ξ) ha hd
  rw [sel_lam, abs_mul, abs_div, abs_mul, abs_of_nonneg hT, abs_of_pos hG,
    abs_of_nonneg (Nat.cast_nonneg d.totient : (0 : ℝ) ≤ d.totient), div_mul_eq_mul_div,
    div_le_one hG, mul_assoc]
  calc |((μ d : ℤ) : ℝ)| * ((d.totient : ℝ) * ∑ e ∈ sel_D a y ξ with d ∣ e, hf e)
      ≤ (d.totient : ℝ) * ∑ e ∈ sel_D a y ξ with d ∣ e, hf e :=
        mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) hT) hmu
    _ ≤ Gf a y ξ := hk

/-! ### The Λ² inequality -/

private theorem sel_dvd_iff {m₀ d1 d2 : ℕ} (hc : Nat.Coprime m₀ (Nat.lcm d1 d2)) (n : ℤ) :
    ((m₀ * Nat.lcm d1 d2 : ℕ) : ℤ) ∣ n ↔ (m₀ : ℤ) ∣ n ∧ (d1 : ℤ) ∣ n ∧ (d2 : ℤ) ∣ n := by
  simp only [Int.ofNat_dvd_left]
  constructor
  · intro h
    exact ⟨(dvd_mul_right _ _).trans h, Nat.lcm_dvd_iff.mp ((dvd_mul_left _ _).trans h)⟩
  · rintro ⟨h1, h2⟩
    exact hc.mul_dvd_of_dvd_of_dvd h1 (Nat.lcm_dvd_iff.mpr h2)

private theorem sel_sum_eq_one {a : ℤ} {y ξ : ℝ} (hξ : 1 < ξ) (lam : ℕ → ℝ) (hlam1 : lam 1 = 1) {n
    : ℤ}
    (hT : ∀ q ∈ sievePrimes a y, ¬ (q : ℤ) ∣ n) :
    ∑ d ∈ sel_D a y ξ, (if (d : ℤ) ∣ n then lam d else 0) = 1 := by
  rw [sum_eq_single 1]
  · simp [hlam1]
  · intro d hd hd1
    refine ite_eq_right fun hdn => ?_
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hd1
    have hdP : d ∣ Pz a y := (sel_mem_D.mp hd).1
    exact hT q (sel_prime_dvd_P hq (hqd.trans hdP)) ((Int.natCast_dvd_natCast.mpr hqd).trans hdn)
  · intro h; exact absurd (sel_one_mem_D hξ) h

private theorem sel_pointwise {a : ℤ} {y ξ : ℝ} (hξ : 1 < ξ) {m₀ : ℕ} (hm₀P : Nat.Coprime m₀ (Pz a
    y))
    (lam : ℕ → ℝ) (hlam1 : lam 1 = 1) (p : ℕ) (w : ℝ) (hw : 0 ≤ w) :
    (if p.Prime ∧ (m₀ : ℤ) ∣ (p : ℤ) + a ∧ ∀ q ∈ sievePrimes a y, ¬ (q : ℤ) ∣ (p : ℤ) + a
      then w else 0) ≤
    ∑ d1 ∈ sel_D a y ξ, ∑ d2 ∈ sel_D a y ξ, lam d1 * lam d2 *
      (if p.Prime ∧ ((m₀ * Nat.lcm d1 d2 : ℕ) : ℤ) ∣ (p : ℤ) - -a then w else 0) := by
  have hsub : (p : ℤ) - -a = (p : ℤ) + a := by ring
  simp only [hsub]
  have hcop : ∀ d1 ∈ sel_D a y ξ, ∀ d2 ∈ sel_D a y ξ, Nat.Coprime m₀ (Nat.lcm d1 d2) :=
    fun d1 h1 d2 h2 => hm₀P.coprime_dvd_right (Nat.lcm_dvd (sel_mem_D.mp h1).1 (sel_mem_D.mp h2).1)
  by_cases hpm : p.Prime ∧ (m₀ : ℤ) ∣ (p : ℤ) + a
  · have hR : ∑ d1 ∈ sel_D a y ξ, ∑ d2 ∈ sel_D a y ξ, lam d1 * lam d2 *
        (if p.Prime ∧ ((m₀ * Nat.lcm d1 d2 : ℕ) : ℤ) ∣ (p : ℤ) + a then w else 0) =
        w * (∑ d ∈ sel_D a y ξ, (if (d : ℤ) ∣ (p : ℤ) + a then lam d else 0)) ^ 2 := by
      rw [sq, sum_mul_sum, mul_sum]
      refine sum_congr rfl fun d1 h1 => ?_
      rw [mul_sum]
      refine sum_congr rfl fun d2 h2 => ?_
      simp only [sel_dvd_iff (hcop d1 h1 d2 h2)]
      by_cases e1 : (d1 : ℤ) ∣ (p : ℤ) + a <;> by_cases e2 : (d2 : ℤ) ∣ (p : ℤ) + a <;>
        simp only [e1, e2, hpm, and_true, and_false, and_self, ↓reduceIte, mul_zero, mul_comm]
    rw [hR]
    by_cases hT : ∀ q ∈ sievePrimes a y, ¬ (q : ℤ) ∣ (p : ℤ) + a
    · rw [ite_eq_left ⟨hpm.1, hpm.2, hT⟩, sel_sum_eq_one hξ lam hlam1 hT]; ring_nf; rfl
    · rw [ite_eq_right (fun h => hT h.2.2)]; positivity
  · rw [ite_eq_right (fun h => hpm ⟨h.1, h.2.1⟩)]
    refine le_of_eq (sum_eq_zero fun d1 h1 => sum_eq_zero fun d2 h2 => ?_).symm
    rw [ite_eq_right, mul_zero]
    intro h
    exact hpm ⟨h.1, ((sel_dvd_iff (hcop d1 h1 d2 h2) _).mp h.2).1⟩

private theorem sel_w_nonneg {x : ℝ} (hx : 0 < x) {p : ℕ} (hp : p ∈ range (⌊x⌋₊ + 1)) :
    0 ≤ Real.log p * (1 - p / x) := by
  have hpx : (p : ℝ) ≤ x := by
    have := Nat.lt_succ_iff.mp (mem_range.mp hp)
    exact le_trans (by exact_mod_cast this) (Nat.floor_le hx.le)
  exact mul_nonneg (Real.log_natCast_nonneg p) (by rw [sub_nonneg, div_le_one hx]; exact hpx)

private theorem sel_sieve_ineq {a : ℤ} {x : ℝ} (hx : 0 < x) {m₀ : ℕ} {y ξ : ℝ} (hξ : 1 < ξ)
    (hm₀P : Nat.Coprime m₀ (Pz a y)) (lam : ℕ → ℝ) (hlam1 : lam 1 = 1) :
    Tw a x m₀ y ≤ ∑ d1 ∈ sel_D a y ξ, ∑ d2 ∈ sel_D a y ξ,
      lam d1 * lam d2 * thw x (m₀ * Nat.lcm d1 d2) (-a) := by
  rw [Tw, sum_filter]
  calc _ ≤ ∑ p ∈ range (⌊x⌋₊ + 1), ∑ d1 ∈ sel_D a y ξ, ∑ d2 ∈ sel_D a y ξ, lam d1 * lam d2 *
        (if p.Prime ∧ ((m₀ * Nat.lcm d1 d2 : ℕ) : ℤ) ∣ (p : ℤ) - -a
          then Real.log p * (1 - p / x) else 0) :=
        sum_le_sum fun p hp => sel_pointwise hξ hm₀P lam hlam1 p _ (sel_w_nonneg hx hp)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d1 _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun d2 _ => ?_
      rw [thw, sum_filter, mul_sum]

/-! ### Conclusion -/

private theorem selberg_upper (a : ℤ) (ha : Even a) (x : ℝ) (hx : 0 < x) (m₀ : ℕ)
    (y ξ : ℝ) (hξ : 1 < ξ)
    (hm₀P : Nat.Coprime m₀ (Pz a y)) :
    Tw a x m₀ y ≤ x / (2 * (m₀.totient : ℝ)) / Gf a y ξ +
      ∑ d₁ ∈ (Pz a y).divisors.filter (fun d : ℕ => (d : ℝ) < ξ),
        ∑ d₂ ∈ (Pz a y).divisors.filter (fun d : ℕ => (d : ℝ) < ξ),
          |rem a x (m₀ * Nat.lcm d₁ d₂)| := by
  refine (sel_sieve_ineq hx hξ hm₀P (sel_lam a y ξ) (sel_lam_one hξ)).trans ?_
  have hsplit : ∀ d1 ∈ sel_D a y ξ, ∀ d2 ∈ sel_D a y ξ,
      sel_lam a y ξ d1 * sel_lam a y ξ d2 * thw x (m₀ * Nat.lcm d1 d2) (-a) ≤
        x / (2 * (m₀.totient : ℝ)) * (sel_lam a y ξ d1 * sel_lam a y ξ d2 * sel_nu (d1.lcm d2)) +
          |rem a x (m₀ * Nat.lcm d1 d2)| := by
    intro d1 h1 d2 h2
    have hl : Nat.lcm d1 d2 ∣ Pz a y := Nat.lcm_dvd (sel_mem_D.mp h1).1 (sel_mem_D.mp h2).1
    have hc : Nat.Coprime m₀ (Nat.lcm d1 d2) := hm₀P.coprime_dvd_right hl
    have hthw : thw x (m₀ * Nat.lcm d1 d2) (-a) =
        x / (2 * (m₀.totient : ℝ)) * sel_nu (d1.lcm d2) + rem a x (m₀ * Nat.lcm d1 d2) := by
      rw [rem, sel_nu_apply, Nat.totient_mul hc, Nat.cast_mul]; ring
    have hb1 := sel_lam_abs_le ha hξ (sel_mem_D.mp h1).1
    have hb2 := sel_lam_abs_le ha hξ (sel_mem_D.mp h2).1
    have hr : sel_lam a y ξ d1 * sel_lam a y ξ d2 * rem a x (m₀ * Nat.lcm d1 d2) ≤
        |rem a x (m₀ * Nat.lcm d1 d2)| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul]
      have h0 := abs_nonneg (rem a x (m₀ * Nat.lcm d1 d2))
      calc |sel_lam a y ξ d1| * |sel_lam a y ξ d2| * |rem a x (m₀ * Nat.lcm d1 d2)|
          ≤ 1 * 1 * |rem a x (m₀ * Nat.lcm d1 d2)| := by gcongr
        _ = |rem a x (m₀ * Nat.lcm d1 d2)| := by ring
    have e : sel_lam a y ξ d1 * sel_lam a y ξ d2 *
        (x / (2 * (m₀.totient : ℝ)) * sel_nu (d1.lcm d2)) =
        x / (2 * (m₀.totient : ℝ)) *
          (sel_lam a y ξ d1 * sel_lam a y ξ d2 * sel_nu (d1.lcm d2)) := by
      ring
    rw [hthw, mul_add, e]
    linarith
  calc _ ≤ ∑ d1 ∈ sel_D a y ξ, ∑ d2 ∈ sel_D a y ξ,
        (x / (2 * (m₀.totient : ℝ)) * (sel_lam a y ξ d1 * sel_lam a y ξ d2 * sel_nu (d1.lcm d2)) +
          |rem a x (m₀ * Nat.lcm d1 d2)|) :=
        sum_le_sum fun d1 h1 => sum_le_sum fun d2 h2 => hsplit d1 h1 d2 h2
    _ = x / (2 * (m₀.totient : ℝ)) * ∑ d1 ∈ sel_D a y ξ, ∑ d2 ∈ sel_D a y ξ,
          sel_lam a y ξ d1 * sel_lam a y ξ d2 * sel_nu (d1.lcm d2) +
        ∑ d1 ∈ sel_D a y ξ, ∑ d2 ∈ sel_D a y ξ, |rem a x (m₀ * Nat.lcm d1 d2)| := by
      simp only [sum_add_distrib, mul_sum]
    _ = _ := by rw [sel_Q ha hξ, mul_one_div]; rfl

end

end SelbergSieve

section BuchstabIdentity

open Real Finset Filter

private theorem buch_mem_sieve {a : ℤ} {y : ℝ} {p : ℕ} :
    p ∈ sievePrimes a y ↔ p.Prime ∧ ¬ (p : ℤ) ∣ a ∧ (p : ℝ) < y := by
  unfold sievePrimes
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨-, h⟩; exact h
  · rintro ⟨h1, h2, h3⟩; exact ⟨Nat.lt_ceil.mpr h3, h1, h2, h3⟩

private theorem buch_Tw_eq (a : ℤ) (x : ℝ) (m₀ : ℕ) (y : ℝ) :
    Tw a x m₀ y = ∑ p ∈ range (⌊x⌋₊ + 1), if (p.Prime ∧ (m₀ : ℤ) ∣ (p : ℤ) + a ∧
      ∀ q ∈ sievePrimes a y, ¬ (q : ℤ) ∣ (p : ℤ) + a) then Real.log p * (1 - p / x) else 0 := by
  unfold Tw; rw [sum_filter]

private theorem buch_point (a : ℤ) (w z : ℝ) (hwz : w ≤ z) (p : ℕ) (F : ℝ) :
    (if (p.Prime ∧ ((1 : ℕ) : ℤ) ∣ (p : ℤ) + a ∧
        ∀ q ∈ sievePrimes a w, ¬ (q : ℤ) ∣ (p : ℤ) + a) then F else 0)
    = (if (p.Prime ∧ ((1 : ℕ) : ℤ) ∣ (p : ℤ) + a ∧
        ∀ q ∈ sievePrimes a z, ¬ (q : ℤ) ∣ (p : ℤ) + a) then F else 0)
      + ∑ q ∈ sievePrimes a z \ sievePrimes a w,
        (if (p.Prime ∧ (q : ℤ) ∣ (p : ℤ) + a ∧
          ∀ q' ∈ sievePrimes a (q : ℝ), ¬ (q' : ℤ) ∣ (p : ℤ) + a) then F else 0) := by
  by_cases hp : p.Prime
  swap
  · simp [hp]
  have h1 : ((1 : ℕ) : ℤ) ∣ (p : ℤ) + a := by simp
  have hsub : sievePrimes a w ⊆ sievePrimes a z := fun q hq => by
    rw [buch_mem_sieve] at hq ⊢; exact ⟨hq.1, hq.2.1, hq.2.2.trans_le hwz⟩
  by_cases hz : ∀ q ∈ sievePrimes a z, ¬ (q : ℤ) ∣ (p : ℤ) + a
  · have hw : ∀ q ∈ sievePrimes a w, ¬ (q : ℤ) ∣ (p : ℤ) + a := fun q hq => hz q (hsub hq)
    rw [ite_eq_left ⟨hp, h1, hw⟩, ite_eq_left ⟨hp, h1, hz⟩, sum_eq_zero, add_zero]
    intro q hq
    rw [ite_eq_right]
    rintro ⟨-, hd, -⟩
    exact hz q (Finset.mem_sdiff.mp hq).1 hd
  rw [ite_eq_right (show ¬ (p.Prime ∧ ((1 : ℕ) : ℤ) ∣ (p : ℤ) + a ∧
      ∀ q ∈ sievePrimes a z, ¬ (q : ℤ) ∣ (p : ℤ) + a) from fun h => hz h.2.2), zero_add]
  by_cases hw : ∀ q ∈ sievePrimes a w, ¬ (q : ℤ) ∣ (p : ℤ) + a
  · rw [ite_eq_left ⟨hp, h1, hw⟩]
    push Not at hz
    have hne : ((sievePrimes a z \ sievePrimes a w).filter
        (fun q : ℕ => (q : ℤ) ∣ (p : ℤ) + a)).Nonempty := by
      obtain ⟨q, hq, hd⟩ := hz
      exact ⟨q, mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hq, fun h => hw q h hd⟩, hd⟩⟩
    obtain ⟨q₀, hq₀, hmin⟩ := exists_min_image _ id hne
    rw [mem_filter] at hq₀
    have h0 := buch_mem_sieve.mp (Finset.mem_sdiff.mp hq₀.1).1
    rw [sum_eq_single q₀]
    · rw [ite_eq_left]
      refine ⟨hp, hq₀.2, fun q' hq' hd => ?_⟩
      rw [buch_mem_sieve] at hq'
      by_cases hq'w : (q' : ℝ) < w
      · exact hw q' (buch_mem_sieve.mpr ⟨hq'.1, hq'.2.1, hq'w⟩) hd
      · have hmem : q' ∈ (sievePrimes a z \ sievePrimes a w).filter
            (fun q : ℕ => (q : ℤ) ∣ (p : ℤ) + a) := by
          refine mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨buch_mem_sieve.mpr ⟨hq'.1, hq'.2.1, ?_⟩,
              ?_⟩, hd⟩
          · exact hq'.2.2.trans h0.2.2
          · intro h; exact hq'w (buch_mem_sieve.mp h).2.2
        have h2 : q₀ ≤ q' := hmin q' hmem
        have h3 : (q₀ : ℝ) ≤ q' := by exact_mod_cast h2
        linarith [hq'.2.2]
    · intro q hq hne'
      rw [ite_eq_right]
      rintro ⟨-, hd, hall⟩
      have hle : q₀ ≤ q := hmin q (mem_filter.mpr ⟨hq, hd⟩)
      have hlt : q₀ < q := lt_of_le_of_ne hle (Ne.symm hne')
      exact hall q₀ (buch_mem_sieve.mpr ⟨h0.1, h0.2.1, by exact_mod_cast hlt⟩) hq₀.2
    · intro h; exact absurd hq₀.1 h
  · rw [ite_eq_right (fun h => hw h.2.2), sum_eq_zero]
    intro q hq
    rw [ite_eq_right]
    rintro ⟨-, -, hall⟩
    apply hw
    intro q' hq'
    apply hall q'
    have hqm := buch_mem_sieve.mp (Finset.mem_sdiff.mp hq).1
    have hqw : ¬ (q : ℝ) < w := fun h =>
      (Finset.mem_sdiff.mp hq).2 (buch_mem_sieve.mpr ⟨hqm.1, hqm.2.1, h⟩)
    rw [buch_mem_sieve] at hq' ⊢
    exact ⟨hq'.1, hq'.2.1, by linarith [hq'.2.2]⟩

private theorem buchstab (a : ℤ) (x w z : ℝ) (hwz : w ≤ z) :
    Tw a x 1 z = Tw a x 1 w - ∑ q ∈ sievePrimes a z \ sievePrimes a w, Tw a x q q := by
  rw [eq_sub_iff_add_eq]
  simp only [buch_Tw_eq]
  rw [sum_comm, ← sum_add_distrib]
  exact sum_congr rfl fun p _ => (buch_point a w z hwz p _).symm

private theorem buch_sieve_eq_filter (a : ℤ) (y : ℝ) :
    sievePrimes a y = (range ⌈y⌉₊).filter (fun p : ℕ => p.Prime ∧ ¬ (p : ℤ) ∣ a) := by
  ext p
  rw [buch_mem_sieve, mem_filter, mem_range, Nat.lt_ceil]
  tauto

/-- Partial products of `1 - 1/(p-1)` over sieving primes below a natural bound. -/
private def buch_g (a : ℤ) (n : ℕ) : ℝ :=
  ∏ p ∈ (range n).filter (fun p : ℕ => p.Prime ∧ ¬ (p : ℤ) ∣ a), (1 - 1 / ((p : ℝ) - 1))

private theorem buch_Vf_eq (a : ℤ) (y : ℝ) : Vf a y = buch_g a ⌈y⌉₊ := by
  unfold Vf buch_g; rw [buch_sieve_eq_filter]

private theorem buch_g_tel (a : ℤ) (N M : ℕ) (h : N ≤ M) :
    buch_g a N - buch_g a M = ∑ n ∈ (Ico N M).filter (fun p : ℕ => p.Prime ∧ ¬ (p : ℤ) ∣ a),
      buch_g a n / ((n : ℝ) - 1) := by
  induction M, h using Nat.le_induction with
  | base => simp
  | succ M hNM ih =>
    have hg : buch_g a (M + 1) = buch_g a M *
        (if M.Prime ∧ ¬ (M : ℤ) ∣ a then (1 - 1 / ((M : ℝ) - 1)) else 1) := by
      unfold buch_g
      rw [range_add_one, filter_insert]
      split_ifs with hM
      · rw [prod_insert (by simp), mul_comm]
      · rw [mul_one]
    rw [show Ico N (M + 1) = insert M (Ico N M) from Nat.Ico_succ_right_eq_insert_Ico hNM,
      filter_insert, hg]
    split_ifs with hM
    · rw [sum_insert (by simp), ← ih]; ring
    · rw [mul_one, ← ih]

private theorem V_telescope (a : ℤ) (w z : ℝ) (hwz : w ≤ z) :
    Vf a w - Vf a z = ∑ q ∈ sievePrimes a z \ sievePrimes a w, Vf a q / ((q : ℝ) - 1) := by
  have hc : ⌈w⌉₊ ≤ ⌈z⌉₊ := Nat.ceil_mono hwz
  rw [buch_Vf_eq, buch_Vf_eq, buch_g_tel a _ _ hc]
  have hS : sievePrimes a z \ sievePrimes a w =
      (Ico ⌈w⌉₊ ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ ¬ (p : ℤ) ∣ a) := by
    ext p
    rw [Finset.mem_sdiff, buch_sieve_eq_filter, buch_sieve_eq_filter, mem_filter, mem_filter,
        mem_filter,
      mem_range, mem_range, mem_Ico]
    by_cases hP : p.Prime ∧ ¬ (p : ℤ) ∣ a
    · simp only [hP, not_false_eq_true, and_true, not_lt]
      omega
    · simp only [hP, and_false, false_and, not_false_eq_true]
  rw [hS]
  refine sum_congr rfl fun q _ => ?_
  rw [buch_Vf_eq, Nat.ceil_natCast]


private theorem buch_Pz_ne_zero (a : ℤ) (y : ℝ) : Pz a y ≠ 0 := by
  unfold Pz
  rw [prod_ne_zero_iff]
  intro p hp
  exact (buch_mem_sieve.mp hp).1.ne_zero

private theorem buch_prime_dvd_Pz {a : ℤ} {y : ℝ} {r : ℕ} (hr : r.Prime) (h : r ∣ Pz a y) :
    r ∈ sievePrimes a y := by
  unfold Pz at h
  obtain ⟨p, hp, hrp⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp h
  rwa [(Nat.prime_dvd_prime_iff_eq hr (buch_mem_sieve.mp hp).1).mp hrp]

private theorem buch_Pz_primeFactors (a : ℤ) (y : ℝ) : (Pz a y).primeFactors = sievePrimes a y :=
  Nat.primeFactors_prod fun _ hp => (buch_mem_sieve.mp hp).1

private theorem buch_Pz_squarefree (a : ℤ) (y : ℝ) : Squarefree (Pz a y) := by
  have h := Nat.squarefree_prod_primeFactors (Pz a y)
  rwa [buch_Pz_primeFactors] at h

private theorem buch_coprime_Pz (a : ℤ) (y : ℝ) : Nat.Coprime (Pz a y) a.natAbs := by
  unfold Pz
  apply Nat.Coprime.prod_left
  intro p hp
  have h := buch_mem_sieve.mp hp
  exact (Nat.Prime.coprime_iff_not_dvd h.1).mpr (fun hd => h.2.1 (Int.natCast_dvd.mpr hd))

private theorem buch_card_sigma (P : Finset ℕ) :
    (P.powerset.sigma (fun A => A.powerset)).card = 3 ^ P.card := by
  rw [card_sigma]
  simp only [card_powerset]
  have h := Finset.sum_pow_mul_eq_add_pow (2 : ℕ) 1 P
  simp only [one_pow, mul_one] at h
  rw [h]

private theorem buch_pf_lcm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors, mem_union]
  constructor
  · rintro ⟨hp, hd, -⟩
    rcases (Nat.Prime.dvd_mul hp).mp (hd.trans (Nat.lcm_dvd_mul a b)) with h | h
    · exact Or.inl ⟨hp, h, ha⟩
    · exact Or.inr ⟨hp, h, hb⟩
  · rintro (⟨hp, h, -⟩ | ⟨hp, h, -⟩)
    · exact ⟨hp, h.trans (Nat.dvd_lcm_left a b), Nat.lcm_ne_zero ha hb⟩
    · exact ⟨hp, h.trans (Nat.dvd_lcm_right a b), Nat.lcm_ne_zero ha hb⟩

private theorem buch_lt_of_dvd {a : ℤ} {q q' d₁ d₂ : ℕ} (hq : q.Prime) (hq' : q'.Prime)
    (hd₁ : d₁ ∣ Pz a q) (hd₂ : d₂ ∣ Pz a q) (hne : q ≠ q') (h : q' ∣ q * Nat.lcm d₁ d₂) :
    q' < q := by
  rcases (Nat.Prime.dvd_mul hq').mp h with h | h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hq' hq).mp h).symm hne
  · have := buch_mem_sieve.mp (buch_prime_dvd_Pz hq' (h.trans (Nat.lcm_dvd hd₁ hd₂)))
    exact_mod_cast this.2.2

private theorem buch_fibre_card (a : ℤ) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (D : ℕ → Finset ℕ)
    (hD : ∀ q ∈ Q, ∀ d ∈ D q, d ∣ Pz a q) (m : ℕ) :
    ((Q.sigma (fun q => D q ×ˢ D q)).filter
      (fun t : (Σ _ : ℕ, ℕ × ℕ) => t.1 * Nat.lcm t.2.1 t.2.2 = m)).card
      ≤ 3 ^ (ArithmeticFunction.cardDistinctFactors m) := by
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, ← buch_card_sigma]
  apply card_le_card_of_injOn (fun t : (Σ _ : ℕ, ℕ × ℕ) =>
    (⟨t.2.1.primeFactors, t.2.1.primeFactors ∩ t.2.2.primeFactors⟩ : Σ _ : Finset ℕ, Finset ℕ))
  · rintro ⟨q, d₁, d₂⟩ ht
    simp only [coe_filter, mem_sigma, mem_product, Set.mem_ofPred_eq] at ht
    obtain ⟨⟨hq, hd₁, hd₂⟩, hm⟩ := ht
    have h0 : ∀ d ∈ D q, d ≠ 0 := fun d hd => ne_zero_of_dvd_ne_zero (buch_Pz_ne_zero a q) (hD q
        hq d hd)
    simp only [coe_sigma, Set.mem_sigma_iff, coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
      coe_subset]
    refine ⟨?_, inter_subset_left⟩
    rw [← hm]
    apply Nat.primeFactors_mono (dvd_mul_of_dvd_right (Nat.dvd_lcm_left _ _) _)
    exact mul_ne_zero (hQ q hq).ne_zero (Nat.lcm_ne_zero (h0 d₁ hd₁) (h0 d₂ hd₂))
  · rintro ⟨q, d₁, d₂⟩ ht ⟨q', d₁', d₂'⟩ ht' heq
    simp only [coe_filter, mem_sigma, mem_product, Set.mem_ofPred_eq] at ht ht'
    obtain ⟨⟨hq, hd₁, hd₂⟩, hm⟩ := ht
    obtain ⟨⟨hq', hd₁', hd₂'⟩, hm'⟩ := ht'
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp heq
    have h3 := eq_of_heq h2
    simp only at h1 h3
    have sq : ∀ q ∈ Q, ∀ d ∈ D q, Squarefree d := fun q hq d hd =>
      (buch_Pz_squarefree a q).squarefree_of_dvd (hD q hq d hd)
    have h0 : ∀ q ∈ Q, ∀ d ∈ D q, d ≠ 0 := fun q hq d hd =>
      ne_zero_of_dvd_ne_zero (buch_Pz_ne_zero a q) (hD q hq d hd)
    have e1 : d₁ = d₁' := by
      rw [← Nat.prod_primeFactors_of_squarefree (sq q hq d₁ hd₁),
        ← Nat.prod_primeFactors_of_squarefree (sq q' hq' d₁' hd₁'), h1]
    have eq : q = q' := by
      by_contra hne
      have a1 := buch_lt_of_dvd (hQ q hq) (hQ q' hq') (hD q hq d₁ hd₁) (hD q hq d₂ hd₂) hne
        (by rw [hm, ← hm']; exact dvd_mul_right _ _)
      have a2 := buch_lt_of_dvd (hQ q' hq') (hQ q hq) (hD q' hq' d₁' hd₁') (hD q' hq' d₂' hd₂')
        (Ne.symm hne) (by rw [hm', ← hm]; exact dvd_mul_right _ _)
      omega
    subst eq e1
    have el : Nat.lcm d₁ d₂ = Nat.lcm d₁ d₂' :=
      Nat.eq_of_mul_eq_mul_left (hQ q hq).pos (hm.trans hm'.symm)
    have hpf := buch_pf_lcm (h0 q hq d₁ hd₁) (h0 q hq d₂ hd₂)
    have hpf' := buch_pf_lcm (h0 q hq d₁ hd₁) (h0 q hq d₂' hd₂')
    have e2 : d₂.primeFactors = d₂'.primeFactors := by
      have k1 : d₂.primeFactors = ((Nat.lcm d₁ d₂).primeFactors \ d₁.primeFactors) ∪
          (d₁.primeFactors ∩ d₂.primeFactors) := by
        rw [hpf]; ext r; simp only [mem_union, Finset.mem_sdiff, mem_inter]; tauto
      have k2 : d₂'.primeFactors = ((Nat.lcm d₁ d₂').primeFactors \ d₁.primeFactors) ∪
          (d₁.primeFactors ∩ d₂'.primeFactors) := by
        rw [hpf']; ext r; simp only [mem_union, Finset.mem_sdiff, mem_inter]; tauto
      rw [k1, k2, el, h3]
    have e3 : d₂ = d₂' := by
      rw [← Nat.prod_primeFactors_of_squarefree (sq q hq d₂ hd₂),
        ← Nat.prod_primeFactors_of_squarefree (sq q hq d₂' hd₂'), e2]
    rw [e3]

private theorem error_aggregate (a : ℤ) (w z Dl : ℝ) (f : ℕ → ℝ) (hf : ∀ m, 0 ≤ f m) :
    ∑ q ∈ sievePrimes a z \ sievePrimes a w,
        ∑ d₁ ∈ (Pz a q).divisors.filter (fun d : ℕ => (d : ℝ) < √(Dl / q)),
          ∑ d₂ ∈ (Pz a q).divisors.filter (fun d : ℕ => (d : ℝ) < √(Dl / q)),
            f (q * Nat.lcm d₁ d₂)
      ≤ ∑ m ∈ (Icc 1 ⌊Dl⌋₊).filter (fun m : ℕ => Nat.Coprime m a.natAbs),
          (3 : ℝ) ^ (ArithmeticFunction.cardDistinctFactors m) * f m := by
  have hL : (∑ q ∈ sievePrimes a z \ sievePrimes a w,
        ∑ d₁ ∈ (Pz a q).divisors.filter (fun d : ℕ => (d : ℝ) < √(Dl / q)),
          ∑ d₂ ∈ (Pz a q).divisors.filter (fun d : ℕ => (d : ℝ) < √(Dl / q)),
            f (q * Nat.lcm d₁ d₂)) =
      ∑ t ∈ (sievePrimes a z \ sievePrimes a w).sigma (fun q =>
        (Pz a q).divisors.filter (fun d : ℕ => (d : ℝ) < √(Dl / q)) ×ˢ
          (Pz a q).divisors.filter (fun d : ℕ => (d : ℝ) < √(Dl / q))),
        f (t.1 * Nat.lcm t.2.1 t.2.2) := by
    rw [sum_sigma]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_product]
  have hQ : ∀ q ∈ sievePrimes a z \ sievePrimes a w, q.Prime := fun q hq =>
    (buch_mem_sieve.mp (Finset.mem_sdiff.mp hq).1).1
  have hD : ∀ q ∈ sievePrimes a z \ sievePrimes a w,
      ∀ d ∈ (Pz a q).divisors.filter (fun d : ℕ => (d : ℝ) < √(Dl / q)), d ∣ Pz a q :=
    fun q _ d hd => (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
  have hmaps : ∀ t ∈ (sievePrimes a z \ sievePrimes a w).sigma (fun q =>
        (Pz a q).divisors.filter (fun d : ℕ => (d : ℝ) < √(Dl / q)) ×ˢ
          (Pz a q).divisors.filter (fun d : ℕ => (d : ℝ) < √(Dl / q))),
      t.1 * Nat.lcm t.2.1 t.2.2 ∈ (Icc 1 ⌊Dl⌋₊).filter (fun m : ℕ => Nat.Coprime m a.natAbs) := by
    rintro ⟨q, d₁, d₂⟩ ht
    simp only [mem_sigma, mem_product, mem_filter, Nat.mem_divisors] at ht
    obtain ⟨hq, ⟨⟨hd₁, -⟩, h₁⟩, ⟨⟨hd₂, -⟩, h₂⟩⟩ := ht
    have hqm := buch_mem_sieve.mp (Finset.mem_sdiff.mp hq).1
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hqm.1.pos
    have hP0 := buch_Pz_ne_zero a q
    have d₁0 : d₁ ≠ 0 := ne_zero_of_dvd_ne_zero hP0 hd₁
    have d₂0 : d₂ ≠ 0 := ne_zero_of_dvd_ne_zero hP0 hd₂
    have hs : 0 < √(Dl / q) := (Nat.cast_nonneg d₁).trans_lt h₁
    have hDq : 0 < Dl / q := Real.sqrt_pos.mp hs
    have hprod : (d₁ : ℝ) * d₂ < Dl / q := by
      calc (d₁ : ℝ) * d₂ < √(Dl / q) * √(Dl / q) :=
            mul_lt_mul'' h₁ h₂ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        _ = Dl / q := Real.mul_self_sqrt hDq.le
    have hlcm : (Nat.lcm d₁ d₂ : ℝ) ≤ d₁ * d₂ := by
      exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero d₁0) (Nat.pos_of_ne_zero d₂0))
        (Nat.lcm_dvd_mul d₁ d₂)
    have hm_lt : ((q * Nat.lcm d₁ d₂ : ℕ) : ℝ) < Dl := by
      push_cast
      calc (q : ℝ) * (Nat.lcm d₁ d₂ : ℝ) ≤ q * (d₁ * d₂) := by gcongr
        _ < q * (Dl / q) := by gcongr
        _ = Dl := by field_simp
    simp only [mem_filter, mem_Icc]
    refine ⟨⟨?_, Nat.le_floor hm_lt.le⟩, ?_⟩
    · exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hqm.1.ne_zero (Nat.lcm_ne_zero d₁0 d₂0))
    · apply Nat.Coprime.mul_left
      · exact (Nat.Prime.coprime_iff_not_dvd hqm.1).mpr (fun hd => hqm.2.1 (Int.natCast_dvd.mpr hd))
      · exact Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd hd₁ hd₂) (buch_coprime_Pz a q)
  rw [hL, ← sum_fiberwise_of_maps_to hmaps]
  refine sum_le_sum fun m _ => ?_
  rw [sum_congr rfl (fun t ht => by rw [(mem_filter.mp ht).2]), sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast buch_fibre_card a _ hQ _ hD m) (hf m)


private theorem buch_card_prog (N m : ℕ) (b : ℤ) :
    ((range (N + 1)).filter (fun n : ℕ => (m : ℤ) ∣ (n : ℤ) - b)).card ≤ N / m + 1 := by
  calc _ ≤ (range (N / m + 1)).card := by
        apply card_le_card_of_injOn (fun n => n / m)
        · intro n hn
          simp only [coe_filter, mem_range, Set.mem_ofPred_eq, coe_range, Set.mem_Iio] at hn ⊢
          exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.lt_succ_iff.mp hn.1))
        · intro n hn n' hn' h
          simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hn hn'
          have hd : (m : ℤ) ∣ (n : ℤ) - n' := by
            have := dvd_sub hn.2 hn'.2
            simpa using this
          have h1 : n % m = n' % m := (Nat.modEq_iff_dvd.mpr hd).symm
          rw [← Nat.div_add_mod n m, ← Nat.div_add_mod n' m]
          simp only at h
          rw [h, h1]
    _ = N / m + 1 := card_range _

private theorem buch_thw_nonneg (x : ℝ) (hx : 0 < x) (m : ℕ) (b : ℤ) : 0 ≤ thw x m b := by
  unfold thw
  apply sum_nonneg
  intro p hp
  simp only [mem_filter, mem_range] at hp
  have hpx : (p : ℝ) ≤ x :=
    le_trans (by exact_mod_cast Nat.lt_succ_iff.mp hp.1) (Nat.floor_le hx.le)
  apply mul_nonneg (Real.log_natCast_nonneg p)
  rw [sub_nonneg, div_le_one hx]; exact hpx

private theorem buch_thw_le (x : ℝ) (hx : 1 ≤ x) (m : ℕ) (b : ℤ) :
    thw x m b ≤ (x / m + 1) * Real.log x := by
  have hx0 : 0 < x := by linarith
  unfold thw
  calc _ ≤ ∑ p ∈ (range (⌊x⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ (m : ℤ) ∣ (p : ℤ) - b),
          Real.log x := by
        apply sum_le_sum
        intro p hp
        simp only [mem_filter, mem_range] at hp
        have hpx : (p : ℝ) ≤ x :=
          le_trans (by exact_mod_cast Nat.lt_succ_iff.mp hp.1) (Nat.floor_le hx0.le)
        have hp1 : (0 : ℝ) < p := by exact_mod_cast hp.2.1.pos
        have h1 : 1 - p / x ≤ 1 := by
          have : 0 ≤ p / x := by positivity
          linarith
        calc Real.log p * (1 - p / x) ≤ Real.log p :=
              mul_le_of_le_one_right (Real.log_natCast_nonneg p) h1
          _ ≤ Real.log x := Real.log_le_log hp1 hpx
    _ = (((range (⌊x⌋₊ + 1)).filter
          (fun p : ℕ => p.Prime ∧ (m : ℤ) ∣ (p : ℤ) - b)).card : ℝ) * Real.log x := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (x / m + 1) * Real.log x := by
        apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg hx)
        have h1 : ((range (⌊x⌋₊ + 1)).filter
            (fun p : ℕ => p.Prime ∧ (m : ℤ) ∣ (p : ℤ) - b)).card ≤
            ((range (⌊x⌋₊ + 1)).filter (fun p : ℕ => (m : ℤ) ∣ (p : ℤ) - b)).card :=
          card_le_card (fun p hp => by
            simp only [mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.2⟩)
        have h2 := (h1.trans (buch_card_prog ⌊x⌋₊ m b))
        have h3 : ((⌊x⌋₊ / m : ℕ) : ℝ) ≤ x / m :=
          Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.floor_le hx0.le) (Nat.cast_nonneg
              _))
        calc (_ : ℝ) ≤ ((⌊x⌋₊ / m + 1 : ℕ) : ℝ) := by exact_mod_cast h2
          _ ≤ x / m + 1 := by push_cast; linarith

private theorem buch_rem_le (a : ℤ) (x : ℝ) (hx : 2 ≤ x) (m : ℕ) (hm : 0 < m) (hmx : (m : ℝ) ≤ x) :
    |rem a x m| ≤ 3 * x * Real.log x / (m.totient : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hφ : (0 : ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have hφm : (m.totient : ℝ) ≤ m := by exact_mod_cast Nat.totient_le m
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hL : 1 / 2 ≤ Real.log x := by
    have := Real.log_two_gt_d9
    have := Real.log_le_log (by norm_num) hx
    linarith
  have h1 := buch_thw_le x (by linarith) m (-a)
  have h0 := buch_thw_nonneg x hx0 m (-a)
  have h2 : x / m + 1 ≤ 2 * x / m.totient := by
    have : 1 ≤ x / m := (one_le_div hm0).mpr hmx
    have : x / m ≤ x / m.totient := div_le_div_of_nonneg_left hx0.le hφ hφm
    have : 2 * x / m.totient = 2 * (x / m.totient) := by ring
    linarith
  have h3 : thw x m (-a) ≤ 2 * x * Real.log x / m.totient := by
    calc _ ≤ (x / m + 1) * Real.log x := h1
      _ ≤ (2 * x / m.totient) * Real.log x :=
          mul_le_mul_of_nonneg_right h2 (by linarith)
      _ = _ := by ring
  have h4 : 0 ≤ x / (2 * (m.totient : ℝ)) := by positivity
  have h5 : x / (2 * (m.totient : ℝ)) ≤ x * Real.log x / m.totient := by
    rw [div_le_div_iff₀ (by positivity) hφ]
    have := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ x * (m.totient : ℝ))
    nlinarith
  unfold rem
  rw [abs_le]
  have e : 3 * x * Real.log x / (m.totient : ℝ) =
      2 * x * Real.log x / m.totient + x * Real.log x / m.totient := by ring
  constructor <;> linarith


/-- The weight `9^ω(m)/φ(m)`. -/
private def buch_g9 (m : ℕ) : ℝ := (9 : ℝ) ^ (ArithmeticFunction.cardDistinctFactors m) /
    (m.totient : ℝ)

private theorem buch_g9_nonneg (m : ℕ) : 0 ≤ buch_g9 m := by unfold buch_g9; positivity

private theorem buch_g9_one : buch_g9 1 = 1 := by simp [buch_g9]

private theorem buch_g9_mul {m n : ℕ} (h : m.Coprime n) : buch_g9 (m * n) = buch_g9 m * buch_g9 n
    := by
  unfold buch_g9
  rw [ArithmeticFunction.cardDistinctFactors_mul h, Nat.totient_mul h, pow_add, Nat.cast_mul,
    mul_div_mul_comm]

private theorem buch_g9_pow_succ {p : ℕ} (hp : p.Prime) (n : ℕ) :
    buch_g9 (p ^ (n + 1)) = (9 / ((p : ℝ) - 1)) * (1 / (p : ℝ)) ^ n := by
  unfold buch_g9
  rw [ArithmeticFunction.cardDistinctFactors_apply_prime_pow hp (Nat.succ_ne_zero n),
    Nat.totient_prime_pow_succ hp, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_lt.le,
    Nat.cast_one, pow_one, one_div_pow]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have : (p : ℝ) - 1 ≠ 0 := by linarith
  have : (p : ℝ) ≠ 0 := by linarith
  field_simp

private theorem buch_g9_summable {p : ℕ} (hp : p.Prime) : Summable (fun n : ℕ => ‖buch_g9 (p ^
    n)‖) := by
  have h : (fun n : ℕ => ‖buch_g9 (p ^ (n + 1))‖) =
      fun n => (9 / ((p : ℝ) - 1)) * (1 / (p : ℝ)) ^ n := by
    funext n; rw [Real.norm_eq_abs, abs_of_nonneg (buch_g9_nonneg _), buch_g9_pow_succ hp]
  rw [← summable_nat_add_iff 1, h]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact (summable_geometric_of_lt_one (by positivity) ((div_lt_one (by linarith)).mpr
      hp1)).mul_left _

private theorem buch_g9_tsum_le {p : ℕ} (hp : p.Prime) : ∑' n : ℕ, buch_g9 (p ^ n) ≤ 1 + 36 / p :=
    by
  have hs : Summable (fun n : ℕ => buch_g9 (p ^ n)) := (buch_g9_summable hp).of_norm
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (1 : ℝ) < p := by linarith
  rw [hs.tsum_eq_zero_add]
  simp only [pow_zero, buch_g9_one, buch_g9_pow_succ hp]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) ((div_lt_one (by linarith)).mpr hp1),
    add_le_add_iff_left]
  have e : (9 / ((p : ℝ) - 1)) * (1 - 1 / (p : ℝ))⁻¹ = 9 * p / (((p : ℝ) - 1) ^ 2) := by
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    have : (p : ℝ) ≠ 0 := by linarith
    field_simp
  rw [e, div_le_div_iff₀ (by nlinarith) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hp2) (by linarith : (0 : ℝ) ≤ 3 * p - 2)]

private theorem buch_g9_sum_le_prod (N : ℕ) :
    ∑ m ∈ Icc 1 N, buch_g9 m ≤ ∏ p ∈ N.primesLE, (1 + 36 / (p : ℝ)) := by
  have hs := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    buch_g9_one (fun h => buch_g9_mul h) (fun hp => buch_g9_summable hp) N.primesLE).2
  rw [filter_true_of_mem (fun _ hp => Nat.prime_of_mem_primesLE hp)] at hs
  have hm : ∀ n ∈ Icc 1 N, n ∈ Nat.factoredNumbers N.primesLE := by
    intro n hn'
    obtain ⟨hn₀, hnN⟩ := mem_Icc.mp hn'
    apply Nat.mem_factoredNumbers_of_primeFactors_subset (by omega)
    intro p hp
    obtain ⟨hpr, hd, -⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hn₀ hd).trans hnN, hpr⟩
  rw [← sum_subtype_of_mem buch_g9 hm]
  refine (sum_le_hasSum _ (fun i _ => buch_g9_nonneg _) hs).trans ?_
  exact prod_le_prod₀ (fun p _ => tsum_nonneg (fun n => buch_g9_nonneg _))
    (fun p hp => buch_g9_tsum_le (Nat.prime_of_mem_primesLE hp))

private theorem buch_g9_bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
    ∑ m ∈ Icc 1 ⌊x⌋₊, buch_g9 m ≤ C * Real.log x ^ (36 : ℕ) := by
  set B := MetaMathlibExt.meisselMertensConstant
  refine ⟨Real.exp (36 * (B + 1)), Real.exp_pos _, ?_⟩
  have hM := MetaMathlibExt.tendsto_sum_primesLE_floor_one_div_sub_log_log
  have hev : ∀ᶠ x : ℝ in atTop,
      ∑ p ∈ ⌊x⌋₊.primesLE, 1 / (p : ℝ) - Real.log (Real.log x) < B + 1 :=
    hM.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hev, eventually_gt_atTop (3 : ℝ)] with x hx hx1
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  refine (buch_g9_sum_le_prod _).trans ?_
  calc ∏ p ∈ ⌊x⌋₊.primesLE, (1 + 36 / (p : ℝ)) ≤ ∏ p ∈ ⌊x⌋₊.primesLE, Real.exp (36 / p) :=
        prod_le_prod₀ (fun p _ => by positivity)
          (fun p _ => by linarith [Real.add_one_le_exp (36 / (p : ℝ))])
    _ = Real.exp (∑ p ∈ ⌊x⌋₊.primesLE, 36 / (p : ℝ)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (36 * (B + 1) + 36 * Real.log (Real.log x)) := by
        apply Real.exp_le_exp.mpr
        have : ∑ p ∈ ⌊x⌋₊.primesLE, 36 / (p : ℝ) = 36 * ∑ p ∈ ⌊x⌋₊.primesLE, 1 / (p : ℝ) := by
          rw [mul_sum]; exact sum_congr rfl fun p _ => by ring
        rw [this]; linarith
    _ = Real.exp (36 * (B + 1)) * Real.log x ^ (36 : ℕ) := by
        rw [Real.exp_add, show (36 : ℝ) * Real.log (Real.log x) = ((36 : ℕ) : ℝ) *
          Real.log (Real.log x) by norm_num, Real.exp_nat_mul, Real.exp_log hlog]

private theorem buch_amgm (u r R t : ℝ) (hr : 0 ≤ r) (hrR : r ≤ R) (ht : 0 < t) :
    u * r ≤ (t * (u ^ 2 * R) + r / t) / 2 := by
  have k : 2 * u ≤ t * u ^ 2 + 1 / t := by
    rw [← sub_nonneg]
    have : t * u ^ 2 + 1 / t - 2 * u = (t * u - 1) ^ 2 / t := by field_simp; ring
    rw [this]; positivity
  calc u * r = (2 * u) * r / 2 := by ring
    _ ≤ (t * u ^ 2 + 1 / t) * r / 2 := by gcongr
    _ = (t * u ^ 2 * r + r / t) / 2 := by ring
    _ ≤ (t * u ^ 2 * R + r / t) / 2 := by gcongr
    _ = (t * (u ^ 2 * R) + r / t) / 2 := by ring

private theorem weighted_bv (a : ℤ) (A : ℝ) (hA : 0 < A) :
    ∃ B C : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop,
      ∑ m ∈ (Icc 1 ⌊√x / Real.log x ^ B⌋₊).filter (fun m : ℕ => Nat.Coprime m a.natAbs),
        (3 : ℝ) ^ (ArithmeticFunction.cardDistinctFactors m) * |rem a x m|
          ≤ C * x / Real.log x ^ A := by
  obtain ⟨C₉, hC₉, h9⟩ := buch_g9_bound
  obtain ⟨B, C₁, hB, hbv⟩ := bv_fixed a (2 * A + 37) (by linarith)
  refine ⟨B, (3 * C₉ + C₁) / 2, hB, ?_⟩
  filter_upwards [h9, hbv, eventually_ge_atTop (Real.exp 1)] with x h9x hbvx hx
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hx2 : 2 ≤ x := he.trans hx
  have hx0 : 0 < x := by linarith
  have hL1 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
  have hL0 : 0 < Real.log x := by linarith
  set L := Real.log x with hLdef
  set M := (Icc 1 ⌊√x / L ^ B⌋₊).filter (fun m : ℕ => Nat.Coprime m a.natAbs) with hMdef
  have hD : √x / L ^ B ≤ x := by
    have h1 : 1 ≤ L ^ B := Real.one_le_rpow hL1 hB.le
    have h2 : √x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith⟩
    exact (div_le_self (Real.sqrt_nonneg _) h1).trans h2
  have hMm : ∀ m ∈ M, 0 < m ∧ (m : ℝ) ≤ x ∧ m ∈ Icc 1 ⌊x⌋₊ := by
    intro m hm
    rw [hMdef, mem_filter, mem_Icc] at hm
    have hmD : m ≤ ⌊x⌋₊ := hm.1.2.trans (Nat.floor_le_floor hD)
    refine ⟨hm.1.1, ?_, mem_Icc.mpr ⟨hm.1.1, hmD⟩⟩
    exact (Nat.cast_le.mpr hmD).trans (Nat.floor_le hx0.le)
  set P := L ^ A with hP
  set Q := L ^ (37 : ℕ) with hQ
  have hP0 : 0 < P := Real.rpow_pos_of_pos hL0 A
  have hQ0 : 0 < Q := by positivity
  set t := 1 / (P * Q) with ht
  have ht0 : 0 < t := by positivity
  have hpt : ∀ m ∈ M, (3 : ℝ) ^ (ArithmeticFunction.cardDistinctFactors m) * |rem a x m| ≤
      (t * (buch_g9 m * (3 * x * L)) + |rem a x m| / t) / 2 := by
    intro m hm
    obtain ⟨hm0, hmx, -⟩ := hMm m hm
    have hr := buch_rem_le a x hx2 m hm0 hmx
    have e : buch_g9 m * (3 * x * L) =
        ((3 : ℝ) ^ (ArithmeticFunction.cardDistinctFactors m)) ^ 2 *
          (3 * x * Real.log x / (m.totient : ℝ)) := by
      unfold buch_g9
      rw [← pow_mul, mul_comm _ 2, pow_mul]
      norm_num
      ring
    rw [e]
    exact buch_amgm _ _ _ _ (abs_nonneg _) hr ht0
  refine (sum_le_sum hpt).trans ?_
  rw [← sum_div, sum_add_distrib, ← mul_sum, ← sum_div, ← sum_mul]
  have hS9 : ∑ m ∈ M, buch_g9 m ≤ C₉ * L ^ (36 : ℕ) :=
    (sum_le_sum_of_subset_of_nonneg (fun m hm => (hMm m hm).2.2)
      (fun m _ _ => buch_g9_nonneg m)).trans h9x
  have hbv' : ∑ m ∈ M, |rem a x m| ≤ C₁ * x / L ^ (2 * A + 37) := hbvx
  have e1 : L ^ (2 * A + 37) = P * P * Q := by
    rw [hP, hQ, ← Real.rpow_natCast, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
    congr 1; push_cast; ring
  rw [e1] at hbv'
  have k1 : t * ((∑ m ∈ M, buch_g9 m) * (3 * x * L)) ≤ 3 * C₉ * x / P := by
    calc t * ((∑ m ∈ M, buch_g9 m) * (3 * x * L)) ≤ t * ((C₉ * L ^ (36 : ℕ)) * (3 * x * L)) := by
          gcongr
      _ = 3 * C₉ * x / P := by
          rw [ht, hQ]; field_simp
  have k2 : (∑ m ∈ M, |rem a x m|) / t ≤ C₁ * x / P := by
    rw [ht, div_div_eq_mul_div, div_one]
    calc (∑ m ∈ M, |rem a x m|) * (P * Q) ≤ C₁ * x / (P * P * Q) * (P * Q) := by gcongr
      _ = C₁ * x / P := by field_simp
  calc (t * ((∑ m ∈ M, buch_g9 m) * (3 * x * L)) + (∑ m ∈ M, |rem a x m|) / t) / 2
      ≤ (3 * C₉ * x / P + C₁ * x / P) / 2 := by gcongr
    _ = (3 * C₉ + C₁) / 2 * x / P := by ring


private theorem buch_boole_all (S : Finset ℕ) (N : ℤ) :
    (if ∀ q ∈ S, ¬ (q : ℤ) ∣ N then (1 : ℝ) else 0) =
      ∏ q ∈ S, (1 - if (q : ℤ) ∣ N then (1 : ℝ) else 0) := by
  split_ifs with h
  · exact (prod_eq_one fun q hq => by rw [ite_eq_right (h q hq), sub_zero]).symm
  · push Not at h
    obtain ⟨q, hq, hqN⟩ := h
    exact (prod_eq_zero hq (by rw [ite_eq_left hqN, sub_self])).symm

private theorem buch_boole_prod (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime) (N : ℤ) :
    ∏ q ∈ T, (if (q : ℤ) ∣ N then (1 : ℝ) else 0) =
      if ((∏ q ∈ T, q : ℕ) : ℤ) ∣ N then 1 else 0 := by
  split_ifs with h
  · exact prod_eq_one fun q hq =>
      by rw [ite_eq_left ((Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem _ hq)).trans h)]
  · have : ¬ ∀ q ∈ T, (q : ℤ) ∣ N := by
      intro hall
      apply h
      rw [Nat.cast_prod]
      apply Finset.prod_dvd_of_coprime
      · intro p hp q hq hpq
        exact Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hT p hp) (hT q hq)).mpr hpq)
      · exact hall
    push Not at this
    obtain ⟨q, hq, hqN⟩ := this
    exact prod_eq_zero hq (by rw [ite_eq_right hqN])

private theorem buch_incl_excl (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (N : ℤ) :
    (if ∀ q ∈ S, ¬ (q : ℤ) ∣ N then (1 : ℝ) else 0) =
      ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * (if ((∏ q ∈ T, q : ℕ) : ℤ) ∣ N then 1 else 0) := by
  rw [buch_boole_all]
  simp only [sub_eq_add_neg]
  rw [prod_one_add]
  refine sum_congr rfl fun T hT => ?_
  rw [prod_neg, buch_boole_prod T (fun q hq => hS q (mem_powerset.mp hT hq))]

private theorem buch_Tw_incl (a : ℤ) (x w : ℝ) :
    Tw a x 1 w = ∑ T ∈ (sievePrimes a w).powerset,
      (-1 : ℝ) ^ T.card * thw x (∏ q ∈ T, q) (-a) := by
  rw [buch_Tw_eq]
  have hpt : ∀ p ∈ range (⌊x⌋₊ + 1),
      (if (p.Prime ∧ ((1 : ℕ) : ℤ) ∣ (p : ℤ) + a ∧
        ∀ q ∈ sievePrimes a w, ¬ (q : ℤ) ∣ (p : ℤ) + a) then Real.log p * (1 - p / x) else 0)
      = ∑ T ∈ (sievePrimes a w).powerset, (-1 : ℝ) ^ T.card *
        (if (p.Prime ∧ ((∏ q ∈ T, q : ℕ) : ℤ) ∣ (p : ℤ) - -a) then
          Real.log p * (1 - p / x) else 0) := by
    intro p _
    have hI := buch_incl_excl (sievePrimes a w) (fun q hq => (buch_mem_sieve.mp hq).1)
      ((p : ℤ) + a)
    by_cases hp : p.Prime
    · simp only [hp, true_and, Nat.cast_one, one_dvd, sub_neg_eq_add]
      have e : (if ∀ q ∈ sievePrimes a w, ¬ (q : ℤ) ∣ (p : ℤ) + a then
          Real.log p * (1 - p / x) else 0) = Real.log p * (1 - p / x) *
          (if ∀ q ∈ sievePrimes a w, ¬ (q : ℤ) ∣ (p : ℤ) + a then (1 : ℝ) else 0) := by
        split_ifs <;> simp
      rw [e, hI, mul_sum]
      refine sum_congr rfl fun T _ => ?_
      split_ifs <;> ring
    · simp [hp]
  rw [sum_congr rfl hpt, sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [← mul_sum]
  unfold thw
  rw [sum_filter]

private theorem buch_totient_prod (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime) :
    ((∏ q ∈ T, q).totient : ℝ) = ∏ q ∈ T, ((q : ℝ) - 1) := by
  have h := Nat.totient_mul_prod_primeFactors (∏ q ∈ T, q)
  rw [Nat.primeFactors_prod hT] at h
  have hpos : 0 < ∏ q ∈ T, q := prod_pos fun q hq => (hT q hq).pos
  have h2 : (∏ q ∈ T, q).totient = ∏ q ∈ T, (q - 1) :=
    Nat.eq_of_mul_eq_mul_right hpos (h.trans (mul_comm _ _))
  rw [h2, Nat.cast_prod]
  refine prod_congr rfl fun q hq => ?_
  rw [Nat.cast_sub (hT q hq).one_lt.le, Nat.cast_one]

private theorem buch_main_term (a : ℤ) (x w : ℝ) :
    x * Vf a w / 2 = ∑ T ∈ (sievePrimes a w).powerset,
      (-1 : ℝ) ^ T.card * (x / (2 * ((∏ q ∈ T, q).totient : ℝ))) := by
  have hS : ∀ q ∈ sievePrimes a w, q.Prime := fun q hq => (buch_mem_sieve.mp hq).1
  unfold Vf
  rw [prod_congr rfl (fun (p : ℕ) _ => (sub_eq_add_neg (1 : ℝ) (1 / ((p : ℝ) - 1)))), prod_one_add,
    mul_sum, sum_div]
  refine sum_congr rfl fun T hT => ?_
  have hT' : ∀ q ∈ T, q.Prime := fun q hq => hS q (mem_powerset.mp hT hq)
  rw [prod_neg, buch_totient_prod T hT', prod_div_distrib, prod_const_one]
  have : (0 : ℝ) < ∏ q ∈ T, ((q : ℝ) - 1) := prod_pos fun q hq => by
    have h2 : (2 : ℝ) ≤ q := by exact_mod_cast (hT' q hq).two_le
    linarith
  field_simp

private theorem buch_thw_eq_firstMean (x : ℝ) (a : ℤ) (d : ℕ) :
    thw x d (-a) = PerronKernel.firstMean (Chebyshev.primeClassWeight ((-a : ℤ) : ZMod d)) x := by
  unfold thw PerronKernel.firstMean Chebyshev.primeClassWeight
  rw [sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases hn : n.Prime
  · have hiff : ((n : ZMod d) = ((-a : ℤ) : ZMod d)) ↔ (d : ℤ) ∣ (n : ℤ) - -a := by
      rw [eq_comm, ← Int.cast_natCast (R := ZMod d) n, ZMod.intCast_eq_intCast_iff_dvd_sub]
    simp only [hn, true_and, ite_true, ArithmeticFunction.vonMangoldt.residueClass,
      Set.indicator_apply, Set.mem_ofPred_eq]
    by_cases hd' : (d : ℤ) ∣ (n : ℤ) - -a
    · rw [ite_eq_left hd', ite_eq_left (hiff.mpr hd'), ArithmeticFunction.vonMangoldt_apply_prime
        hn]
    · rw [ite_eq_right hd', ite_eq_right (mt hiff.mp hd'), zero_mul]
  · simp [hn]

private theorem buch_SW : ∃ b K : ℝ, 0 < b ∧ 0 < K ∧ ∀ᶠ x : ℝ in atTop, ∀ (a : ℤ) (d : ℕ), 0 < d →
    (d : ℝ) ≤ Real.log x → Nat.Coprime d a.natAbs →
      |thw x d (-a) - x / (2 * (d.totient : ℝ))| ≤ K * x * Real.exp (-b * √(Real.log x)) := by
  obtain ⟨b, K, hb, -, hK, h⟩ := Chebyshev.exists_primeMean_error (B := 1) one_pos
  refine ⟨b, K, hb, hK, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with x hx hx0
  intro a d hd hdx hcop
  have : NeZero d := ⟨hd.ne'⟩
  have hu : IsUnit (((-a : ℤ)) : ZMod d) := by
    rw [ZMod.isUnit_intCast_iff_isCoprime, Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd, Int.natAbs_neg] using hcop
  have e := hx (n := d) (by rwa [Real.rpow_one]) _ hu
  rw [buch_thw_eq_firstMean]
  have e1 : x * PerronKernel.firstMean (Chebyshev.primeClassWeight ((-a : ℤ) : ZMod d)) x -
      x ^ 2 / (2 * (d.totient : ℝ)) = x * (PerronKernel.firstMean
        (Chebyshev.primeClassWeight ((-a : ℤ) : ZMod d)) x - x / (2 * (d.totient : ℝ))) := by
    ring
  have e2 : K * x ^ 2 * Real.exp (-b * √(Real.log x)) =
      x * (K * x * Real.exp (-b * √(Real.log x))) := by ring
  rw [e1, abs_mul, abs_of_pos hx0, e2] at e
  exact le_of_mul_le_mul_left e hx0

private theorem buch_exp_le (b A : ℝ) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, Real.exp (-b * √(Real.log x)) ≤ 1 / Real.log x ^ A := by
  have h := (isLittleO_rpow_exp_pos_mul_atTop (2 * A) hb).bound one_pos
  have hlim := tendsto_sqrt_atTop.comp tendsto_log_atTop
  filter_upwards [hlim.eventually h, eventually_gt_atTop (3 : ℝ)] with x hx hx1
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  simp only [Function.comp, Real.norm_eq_abs, one_mul] at hx
  rw [abs_of_nonneg (by positivity), abs_of_pos (exp_pos _)] at hx
  have e : (√(Real.log x)) ^ (2 * A) = Real.log x ^ A := by
    rw [Real.rpow_mul (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt hL.le]
  rw [e] at hx
  rw [neg_mul, Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hL A) hx

private theorem fixed_w (a : ℤ) (w : ℝ) (A : ℝ) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, |Tw a x 1 w - x * Vf a w / 2| ≤ C * x / Real.log x ^ A := by
  obtain ⟨b, K, hb, hK, hSW⟩ := buch_SW
  refine ⟨2 ^ (sievePrimes a w).card * K, ?_⟩
  filter_upwards [hSW, buch_exp_le b A hb, eventually_gt_atTop 0,
    tendsto_log_atTop.eventually_ge_atTop (Pz a w : ℝ)] with x hx he hx0 hlog
  rw [buch_Tw_incl, buch_main_term, ← sum_sub_distrib]
  have hPz : 0 < Pz a w := Nat.pos_of_ne_zero (buch_Pz_ne_zero a w)
  calc |∑ T ∈ (sievePrimes a w).powerset, ((-1 : ℝ) ^ T.card * thw x (∏ q ∈ T, q) (-a) -
          (-1 : ℝ) ^ T.card * (x / (2 * ((∏ q ∈ T, q).totient : ℝ))))|
      ≤ ∑ T ∈ (sievePrimes a w).powerset, |(-1 : ℝ) ^ T.card * thw x (∏ q ∈ T, q) (-a) -
          (-1 : ℝ) ^ T.card * (x / (2 * ((∏ q ∈ T, q).totient : ℝ)))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ T ∈ (sievePrimes a w).powerset, K * x * Real.exp (-b * √(Real.log x)) := by
        refine sum_le_sum fun T hT => ?_
        rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        have hdvd : (∏ q ∈ T, q) ∣ Pz a w :=
          prod_dvd_prod_of_subset T (sievePrimes a w) (fun q => q) (mem_powerset.mp hT)
        have hT0 : 0 < ∏ q ∈ T, q :=
          prod_pos fun q hq => (buch_mem_sieve.mp (mem_powerset.mp hT hq)).1.pos
        refine hx a _ hT0 ?_ (Nat.Coprime.coprime_dvd_left hdvd (buch_coprime_Pz a w))
        exact (Nat.cast_le.mpr (Nat.le_of_dvd hPz hdvd)).trans hlog
    _ = 2 ^ (sievePrimes a w).card * (K * x * Real.exp (-b * √(Real.log x))) := by
        rw [sum_const, card_powerset, nsmul_eq_mul]; push_cast; ring
    _ ≤ 2 ^ (sievePrimes a w).card * (K * x * (1 / Real.log x ^ A)) := by
        gcongr
    _ = 2 ^ (sievePrimes a w).card * K * x / Real.log x ^ A := by ring

end BuchstabIdentity

section SingularConstant

open Real Finset Filter


/-- Local weight `c(p) = 1/(p-2)` for `p ∤ a`, zero otherwise. -/
private def has_c (a : ℤ) (p : ℕ) : ℝ := if p ∣ a.natAbs then 0 else 1 / ((p : ℝ) - 2)

/-- `f(n) = n ∏_{p ∣ n} c(p)` on squarefree `n`. -/
private def has_f (a : ℤ) : ArithmeticFunction ℝ :=
  ⟨fun n => if Squarefree n then (n : ℝ) * ∏ p ∈ n.primeFactors, has_c a p else 0, by simp⟩

private theorem has_f_apply (a : ℤ) (n : ℕ) :
    has_f a n = if Squarefree n then (n : ℝ) * ∏ p ∈ n.primeFactors, has_c a p else 0 := rfl

private theorem has_f_mult (a : ℤ) : (has_f a).IsMultiplicative := by
  refine ⟨by simp [has_f_apply], ?_⟩
  intro m n hmn
  simp only [has_f_apply]
  by_cases hm : Squarefree m <;> by_cases hn : Squarefree n <;>
    simp only [Nat.squarefree_mul hmn, hm, hn, and_self, and_false, false_and, ite_true,
      ite_false, mul_zero, zero_mul]
  rw [Nat.Coprime.primeFactors_mul hmn, prod_union hmn.disjoint_primeFactors]
  push_cast; ring

/-- `g = f * μ`. -/
private def has_g (a : ℤ) : ArithmeticFunction ℝ :=
  has_f a * (ArithmeticFunction.moebius : ArithmeticFunction ℝ)

private theorem has_g_mult (a : ℤ) : (has_g a).IsMultiplicative :=
  (has_f_mult a).mul ArithmeticFunction.isMultiplicative_moebius.intCast

private theorem has_g_zeta (a : ℤ) :
    has_g a * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) = has_f a := by
  rw [has_g, mul_assoc, ArithmeticFunction.coe_moebius_mul_coe_zeta, mul_one]

private theorem has_f_pp (a : ℤ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    has_f a (p ^ k) = ∑ i ∈ range (k + 1), has_g a (p ^ i) := by
  rw [← has_g_zeta, ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]

private theorem has_g_pp_succ (a : ℤ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    has_g a (p ^ (k + 1)) = has_f a (p ^ (k + 1)) - has_f a (p ^ k) := by
  rw [has_f_pp a hp (k + 1), has_f_pp a hp k, sum_range_succ]; ring

private theorem has_f_one (a : ℤ) : has_f a 1 = 1 := (has_f_mult a).map_one

private theorem has_f_prime (a : ℤ) {p : ℕ} (hp : p.Prime) : has_f a p = p * has_c a p := by
  rw [has_f_apply, ite_eq_left hp.squarefree, hp.primeFactors, prod_singleton]

private theorem has_f_pp_two (a : ℤ) {p : ℕ} (hp : p.Prime) (k : ℕ) : has_f a (p ^ (k + 2)) = 0 :=
    by
  rw [has_f_apply, ite_eq_right]
  rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]; omega

private theorem has_g_one (a : ℤ) : has_g a 1 = 1 := (has_g_mult a).map_one

private theorem has_g_p (a : ℤ) {p : ℕ} (hp : p.Prime) : has_g a p = p * has_c a p - 1 := by
  have := has_g_pp_succ a hp 0
  simpa [has_f_prime a hp, has_f_one] using this

private theorem has_g_p2 (a : ℤ) {p : ℕ} (hp : p.Prime) : has_g a (p ^ 2) = -(p * has_c a p) := by
  have := has_g_pp_succ a hp 1
  rw [has_f_pp_two a hp 0, pow_one, has_f_prime a hp] at this
  simpa using this

private theorem has_g_p3 (a : ℤ) {p : ℕ} (hp : p.Prime) (k : ℕ) : has_g a (p ^ (k + 3)) = 0 := by
  rw [has_g_pp_succ a hp (k + 2), has_f_pp_two a hp (k + 1), has_f_pp_two a hp k, sub_zero]

private theorem has_two_dvd (a : ℤ) (ha : Even a) : 2 ∣ a.natAbs :=
  even_iff_two_dvd.mp (Int.natAbs_even.mpr ha)

private theorem has_three_le (a : ℤ) (ha : Even a) {p : ℕ} (hp : p.Prime) (h : ¬ p ∣ a.natAbs) :
    3 ≤ p := by
  have h2 := hp.two_le
  rcases Nat.lt_or_ge p 3 with h3 | h3
  · exfalso; apply h; rw [show p = 2 by omega]; exact has_two_dvd a ha
  · exact h3

private theorem has_g_p_abs (a : ℤ) (ha : Even a) (ha0 : a ≠ 0) {p : ℕ} (hp : p.Prime) :
    |has_g a p| ≤ ((a.natAbs : ℝ) + 6) / p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [has_g_p a hp, has_c, le_div_iff₀ (by linarith)]
  by_cases h : p ∣ a.natAbs
  · have : (p : ℝ) ≤ a.natAbs := by exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr ha0) h
    simp only [h, ite_true, mul_zero, zero_sub, abs_neg, abs_one, one_mul]; linarith
  · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast has_three_le a ha hp h
    simp only [h, ite_false]
    have e1 : (p : ℝ) * (1 / ((p : ℝ) - 2)) - 1 = 2 / ((p : ℝ) - 2) := by
      have : (p : ℝ) - 2 ≠ 0 := by linarith
      field_simp; ring
    rw [e1, abs_of_nonneg (div_nonneg (by norm_num) (by linarith)), div_mul_eq_mul_div,
      div_le_iff₀ (by linarith)]
    nlinarith

private theorem has_g_p2_abs (a : ℤ) (ha : Even a) {p : ℕ} (hp : p.Prime) : |has_g a (p ^ 2)| ≤ 3
    := by
  rw [has_g_p2 a hp, abs_neg, has_c]
  by_cases h : p ∣ a.natAbs
  · simp [h]
  · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast has_three_le a ha hp h
    simp only [h, ite_false]
    rw [abs_of_nonneg (mul_nonneg (by linarith) (div_nonneg (by norm_num) (by linarith))),
      mul_one_div, div_le_iff₀ (by linarith)]
    linarith

/-- `F(n) = g(n)/n`. -/
private def has_F (a : ℤ) (n : ℕ) : ℝ := has_g a n / n

private theorem has_F_zero (a : ℤ) : has_F a 0 = 0 := by simp [has_F]

private theorem has_F_one (a : ℤ) : has_F a 1 = 1 := by simp [has_F, has_g_one]

private theorem has_F_mul (a : ℤ) {m n : ℕ} (hmn : m.Coprime n) :
    has_F a (m * n) = has_F a m * has_F a n := by
  rw [has_F, has_F, has_F, (has_g_mult a).map_mul_of_coprime hmn, Nat.cast_mul,
    mul_div_mul_comm]

private theorem has_F_tsum (a : ℤ) (ha : Even a) {p : ℕ} (hp : p.Prime) :
    ∑' e : ℕ, has_F a (p ^ e) = fa a p := by
  rw [tsum_eq_sum (s := range 3) (fun e he => ?_)]
  · simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, pow_one, has_F,
      has_g_one, has_g_p a hp, has_g_p2 a hp]
    push_cast
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    unfold fa has_c
    by_cases h : p ∣ a.natAbs
    · have hz : ((p : ℤ) ∣ a) := Int.natCast_dvd.mpr h
      simp only [h, hz, ite_true]
      field_simp; ring
    · have hz : ¬ ((p : ℤ) ∣ a) := fun h' => h (Int.natCast_dvd.mp h')
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast has_three_le a ha hp h
      have : (p : ℝ) - 2 ≠ 0 := by linarith
      simp only [h, hz, ite_false]
      field_simp; ring
  · obtain ⟨k, rfl⟩ : ∃ k, e = k + 3 := ⟨e - 3, by simp at he; omega⟩
    simp [has_F, has_g_p3 a hp]

/-- `t(n) = n^{3/4}`. -/
private def has_t (n : ℕ) : ℝ := (n : ℝ) ^ ((3 : ℝ) / 4)

private theorem has_t_nonneg (n : ℕ) : 0 ≤ has_t n := Real.rpow_nonneg (Nat.cast_nonneg _) _

private theorem has_t_pos {n : ℕ} (hn : n ≠ 0) : 0 < has_t n :=
  Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) _

private theorem has_t_mul (m n : ℕ) : has_t (m * n) = has_t m * has_t n := by
  simp only [has_t, Nat.cast_mul]
  exact Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem has_t_le {n : ℕ} (hn : n ≠ 0) : has_t n ≤ n := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  calc has_t n ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le this (by norm_num)
    _ = n := Real.rpow_one _

private theorem has_t_sq (n : ℕ) : has_t n * has_t n = (n : ℝ) ^ ((3 : ℝ) / 2) := by
  rw [has_t, ← Real.rpow_add' (Nat.cast_nonneg _) (by norm_num)]; norm_num

private theorem has_t_summable : Summable (fun n : ℕ => 1 / (has_t n * has_t n)) := by
  simp only [has_t_sq, one_div]
  exact Real.summable_nat_rpow_inv.mpr (by norm_num)

/-- `G(n) = |g(n)| / n^{3/4}`. -/
private def has_G (a : ℤ) (n : ℕ) : ℝ := |has_g a n| / has_t n

private theorem has_G_nonneg (a : ℤ) (n : ℕ) : 0 ≤ has_G a n := div_nonneg (abs_nonneg _)
    (has_t_nonneg n)

private theorem has_G_one (a : ℤ) : has_G a 1 = 1 := by simp [has_G, has_t, has_g_one]

private theorem has_G_mul (a : ℤ) {m n : ℕ} (hmn : m.Coprime n) :
    has_G a (m * n) = has_G a m * has_G a n := by
  rw [has_G, has_G, has_G, (has_g_mult a).map_mul_of_coprime hmn, abs_mul, has_t_mul,
    mul_div_mul_comm]

private theorem has_G_local (a : ℤ) (ha : Even a) (ha0 : a ≠ 0) {p : ℕ} (hp : p.Prime) :
    ∑' e : ℕ, has_G a (p ^ e) ≤ 1 + ((a.natAbs : ℝ) + 9) / (has_t p * has_t p) := by
  rw [tsum_eq_sum (s := range 3) (fun e he => ?_)]
  · simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, pow_one]
    have h1 : has_G a 1 = 1 := has_G_one a
    have htp := has_t_pos hp.ne_zero
    have htle := has_t_le hp.ne_zero
    have hp1 : has_G a p ≤ ((a.natAbs : ℝ) + 6) / (has_t p * has_t p) := by
      rw [has_G, div_le_div_iff₀ htp (by positivity)]
      have := has_g_p_abs a ha ha0 hp
      rw [le_div_iff₀ (by exact_mod_cast hp.pos)] at this
      have h0 : (0 : ℝ) ≤ (a.natAbs : ℝ) + 6 := by positivity
      calc |has_g a p| * (has_t p * has_t p) ≤ |has_g a p| * (p * has_t p) := by
            gcongr
        _ = (|has_g a p| * p) * has_t p := by ring
        _ ≤ ((a.natAbs : ℝ) + 6) * has_t p := by gcongr
    have hp2 : has_G a (p ^ 2) ≤ 3 / (has_t p * has_t p) := by
      rw [has_G, pow_two, has_t_mul, ← pow_two]
      exact div_le_div_of_nonneg_right (has_g_p2_abs a ha hp) (by positivity)
    rw [h1]
    have : ((a.natAbs : ℝ) + 9) / (has_t p * has_t p) =
        ((a.natAbs : ℝ) + 6) / (has_t p * has_t p) + 3 / (has_t p * has_t p) := by ring
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k, e = k + 3 := ⟨e - 3, by simp at he; omega⟩
    simp [has_G, has_g_p3 a hp]

private theorem has_G_zero (a : ℤ) : has_G a 0 = 0 := by simp [has_G]

private theorem has_G_partial (a : ℤ) (ha : Even a) (ha0 : a ≠ 0) (N : ℕ) :
    ∑ n ∈ range N, has_G a n ≤
      Real.exp (((a.natAbs : ℝ) + 9) * ∑' n : ℕ, 1 / (has_t n * has_t n)) := by
  have hE := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f := has_G a) (has_G_one a) (fun {m n} hmn => has_G_mul a hmn) (fun {p} hp => ?_) N
  · have hI := (hasSum_subtype_iff_indicator (f := has_G a)
      (s := (N.smoothNumbers : Set ℕ))).mp hE.2
    have h1 := sum_le_hasSum (range N)
      (fun i _ => Set.indicator_nonneg (fun j _ => has_G_nonneg a j) i) hI
    have h2 : ∑ n ∈ range N, has_G a n =
        ∑ n ∈ range N, (N.smoothNumbers : Set ℕ).indicator (has_G a) n := by
      refine sum_congr rfl fun n hn => ?_
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [has_G_zero, Set.indicator_apply]
      · rw [Set.indicator_of_mem]
        exact Nat.mem_smoothNumbers_of_lt (Nat.pos_of_ne_zero hn0) (mem_range.mp hn)
    rw [h2]
    refine h1.trans ?_
    set K : ℝ := (a.natAbs : ℝ) + 9
    have hK : 0 ≤ K := by positivity
    calc ∏ p ∈ N.primesBelow, ∑' e : ℕ, has_G a (p ^ e)
        ≤ ∏ p ∈ N.primesBelow, Real.exp (K * (1 / (has_t p * has_t p))) := by
          refine Finset.prod_le_prod₀ (fun p _ => tsum_nonneg fun e => has_G_nonneg a _)
            fun p hp => ?_
          have hpp := Nat.prime_of_mem_primesBelow hp
          refine (has_G_local a ha ha0 hpp).trans ?_
          rw [mul_one_div, add_comm]
          exact Real.add_one_le_exp _
      _ = Real.exp (K * ∑ p ∈ N.primesBelow, 1 / (has_t p * has_t p)) := by
          rw [mul_sum, Real.exp_sum]
      _ ≤ Real.exp (K * ∑' n : ℕ, 1 / (has_t n * has_t n)) := by
          gcongr
          exact has_t_summable.sum_le_tsum _ (fun i _ => by
            have := has_t_nonneg i; positivity)
  · refine summable_of_ne_finset_zero (s := range 3) (fun e he => ?_)
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 3 := ⟨e - 3, by simp at he; omega⟩
    simp [has_G, has_g_p3 a hp]

private theorem has_G_summable (a : ℤ) (ha : Even a) (ha0 : a ≠ 0) : Summable (has_G a) :=
  summable_of_sum_range_le (has_G_nonneg a) (has_G_partial a ha ha0)

private theorem has_F_norm_le (a : ℤ) (n : ℕ) : ‖has_F a n‖ ≤ has_G a n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [has_F, has_G]
  · rw [Real.norm_eq_abs, has_F, abs_div, Nat.abs_cast, has_G]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (has_t_pos hn) (has_t_le hn)

private theorem has_F_summable (a : ℤ) (ha : Even a) (ha0 : a ≠ 0) : Summable (fun n => ‖has_F a
    n‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (has_F_norm_le a) (has_G_summable a ha ha0)

/-- `L(n) = |g(n)| log n / n`. -/
private def has_L (a : ℤ) (n : ℕ) : ℝ := |has_g a n| * Real.log n / n

private theorem has_L_nonneg (a : ℤ) (n : ℕ) : 0 ≤ has_L a n :=
  div_nonneg (mul_nonneg (abs_nonneg _) (Real.log_natCast_nonneg n)) (Nat.cast_nonneg n)

private theorem has_L_le (a : ℤ) (n : ℕ) : has_L a n ≤ 4 * has_G a n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [has_L, has_G]
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hlog : Real.log n ≤ (n : ℝ) ^ ((1 : ℝ) / 4) / (1 / 4) :=
    Real.log_le_rpow_div (Nat.cast_nonneg n) (by norm_num)
  have hsplit : (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 4) * has_t n := by
    rw [has_t, ← Real.rpow_add hn']; norm_num
  have hq : 0 < (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hn' _
  have ht := has_t_pos hn
  rw [has_L, has_G]
  calc |has_g a n| * Real.log n / n
      ≤ |has_g a n| * ((n : ℝ) ^ ((1 : ℝ) / 4) / (1 / 4)) / n := by gcongr
    _ = 4 * (|has_g a n| / has_t n) := by
        rw [hsplit]
        field_simp
        rw [← hsplit]

private theorem has_L_summable (a : ℤ) (ha : Even a) (ha0 : a ≠ 0) : Summable (has_L a) :=
  Summable.of_nonneg_of_le (has_L_nonneg a) (has_L_le a) ((has_G_summable a ha ha0).mul_left 4)

/-! ### The singular constant -/

private theorem has_caPartial_eq (a : ℤ) (y : ℝ) :
    caPartial a y = ∏ p ∈ Nat.primesBelow ⌈y⌉₊, fa a p := by
  unfold caPartial
  congr 1
  ext p
  simp only [mem_filter, mem_range, Nat.mem_primesBelow, Nat.lt_ceil]
  tauto

private theorem has_S_tendsto (a : ℤ) (ha : Even a) (ha0 : a ≠ 0) :
    Tendsto (fun n : ℕ => ∏ p ∈ Nat.primesBelow n, fa a p) atTop
      (nhds (∑' n, has_F a n)) := by
  have h := EulerProduct.eulerProduct (f := has_F a) (has_F_one a)
    (fun {m n} hmn => has_F_mul a hmn) (has_F_summable a ha ha0) (has_F_zero a)
  refine h.congr fun n => ?_
  exact prod_congr rfl fun p hp => has_F_tsum a ha (Nat.prime_of_mem_primesBelow hp)

private theorem has_ca_tendsto (a : ℤ) (ha : Even a) (ha0 : a ≠ 0) :
    Tendsto (caPartial a) atTop (nhds (∑' n, has_F a n)) := by
  have := (has_S_tendsto a ha ha0).comp (tendsto_nat_ceil_atTop (α := ℝ))
  refine this.congr fun y => ?_
  simp only [Function.comp_apply, has_caPartial_eq]

private theorem has_ca_eq (a : ℤ) (ha : Even a) (ha0 : a ≠ 0) : ca a = ∑' n, has_F a n :=
  (has_ca_tendsto a ha ha0).limUnder_eq

private theorem has_fa_pos (a : ℤ) (ha : Even a) {p : ℕ} (hp : p.Prime) : 0 < fa a p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold fa
  by_cases h : p ∣ a.natAbs
  · have hz : ((p : ℤ) ∣ a) := Int.natCast_dvd.mpr h
    simp only [hz, ite_true]
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  · have hz : ¬ ((p : ℤ) ∣ a) := fun h' => h (Int.natCast_dvd.mp h')
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast has_three_le a ha hp h
    simp only [hz, ite_false]
    exact div_pos (by nlinarith) (mul_pos (by linarith) (by linarith))

private theorem has_fa_one_le (a : ℤ) (ha : Even a) {p : ℕ} (hp : p.Prime) (h : ¬ p ∣ a.natAbs) :
    1 ≤ fa a p := by
  have hz : ¬ ((p : ℤ) ∣ a) := fun h' => h (Int.natCast_dvd.mp h')
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast has_three_le a ha hp h
  unfold fa
  simp only [hz, ite_false]
  rw [le_div_iff₀ (mul_pos (by linarith) (by linarith))]
  nlinarith

private theorem has_S_pos (a : ℤ) (ha : Even a) (ha0 : a ≠ 0) : 0 < ∑' n, has_F a n := by
  have hpos : 0 < ∏ p ∈ Nat.primesBelow (a.natAbs + 1), fa a p :=
    prod_pos fun p hp => has_fa_pos a ha (Nat.prime_of_mem_primesBelow hp)
  refine lt_of_lt_of_le hpos (ge_of_tendsto (has_S_tendsto a ha ha0) ?_)
  filter_upwards [eventually_ge_atTop (a.natAbs + 1)] with n hn
  refine prod_le_prod_of_subset_of_one_le₀ ?_ ?_ ?_
  · intro p hp
    rw [Nat.mem_primesBelow] at hp ⊢
    exact ⟨by omega, hp.2⟩
  · intro p hp
    exact (has_fa_pos a ha (Nat.prime_of_mem_primesBelow hp)).le
  · intro p hp hpn
    rw [Nat.mem_primesBelow] at hp hpn
    refine has_fa_one_le a ha hp.2 fun hd => hpn ⟨?_, hp.2⟩
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr ha0) hd
    omega

private theorem has_caPartial_pos (a : ℤ) (ha : Even a) (y : ℝ) : 0 < caPartial a y := by
  rw [has_caPartial_eq]
  exact prod_pos fun p hp => has_fa_pos a ha (Nat.prime_of_mem_primesBelow hp)

private theorem ca_spec (a : ℤ) (ha : Even a) (ha0 : a ≠ 0) :
    0 < ca a ∧ Tendsto (caPartial a) atTop (nhds (ca a)) := by
  rw [has_ca_eq a ha ha0]
  exact ⟨has_S_pos a ha ha0, has_ca_tendsto a ha ha0⟩

/-! ### `V` -/

private theorem has_sievePrimes_eq (a : ℤ) (y : ℝ) :
    sievePrimes a y = (Nat.primesBelow ⌈y⌉₊).filter (fun p : ℕ => ¬ (p : ℤ) ∣ a) := by
  unfold sievePrimes
  ext p
  simp only [mem_filter, mem_range, Nat.mem_primesBelow, Nat.lt_ceil]
  tauto

private theorem has_V_mul (a : ℤ) (ha : Even a) (y : ℝ) :
    Vf a y * caPartial a y = ∏ p ∈ Nat.primesBelow ⌈y⌉₊, (1 - 1 / (p : ℝ)) := by
  rw [Vf, has_caPartial_eq, has_sievePrimes_eq,
    ← prod_filter_mul_prod_filter_not (Nat.primesBelow ⌈y⌉₊) (fun p : ℕ => ¬ (p : ℤ) ∣ a),
    ← prod_filter_mul_prod_filter_not (Nat.primesBelow ⌈y⌉₊) (fun p : ℕ => ¬ (p : ℤ) ∣ a)
      (f := fun p : ℕ => 1 - 1 / (p : ℝ)), ← mul_assoc, ← prod_mul_distrib]
  congr 1
  · refine prod_congr rfl fun p hp => ?_
    rw [mem_filter] at hp
    have hpp := Nat.prime_of_mem_primesBelow hp.1
    have h : ¬ p ∣ a.natAbs := fun h' => hp.2 (Int.natCast_dvd.mpr h')
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast has_three_le a ha hpp h
    unfold fa
    simp only [hp.2, ite_false]
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
    have h3 : (p : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  · refine prod_congr rfl fun p hp => ?_
    rw [mem_filter, not_not] at hp
    unfold fa
    simp only [hp.2, ite_true]

private theorem has_one_sub_inv_pos {p : ℕ} (hp : p.Prime) : 0 < 1 - (p : ℝ)⁻¹ := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [sub_pos, inv_lt_one₀ (by linarith)]; linarith

open MathlibExt.NumberTheory.ArithmeticFunction.GronwallSigmaLimsupWanted in
private theorem has_Q_tendsto :
    Tendsto (fun x : ℝ => (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - (p : ℝ)⁻¹)) * Real.log x) atTop
      (nhds (Real.exp (-Real.eulerMascheroniConstant))) := by
  have h := tendsto_sum_log_inv_one_sub_inv_sub_log_log
  have h2 := (Real.continuous_exp.tendsto _).comp h.neg
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  simp only [Function.comp_apply]
  have hlog : 0 < Real.log x := Real.log_pos hx
  rw [neg_sub, Real.exp_sub, Real.exp_log hlog, Real.exp_sum]
  have : ∀ p ∈ Nat.primesLE ⌊x⌋₊, Real.exp (-Real.log (1 - (p : ℝ)⁻¹)) = (1 - (p : ℝ)⁻¹)⁻¹ := by
    intro p hp
    rw [Real.exp_neg, Real.exp_log (has_one_sub_inv_pos (Nat.prime_of_mem_primesLE hp))]
  rw [prod_congr rfl this, prod_inv_distrib, div_inv_eq_mul, mul_comm]

/-- The boundary factor between `p ≤ ⌊y⌋` and `p < y`. -/
private def has_E (y : ℝ) : ℝ :=
  ∏ p ∈ Nat.primesLE ⌊y⌋₊ \ Nat.primesBelow ⌈y⌉₊, (1 - (p : ℝ)⁻¹)

private theorem has_primes_subset (y : ℝ) : Nat.primesBelow ⌈y⌉₊ ⊆ Nat.primesLE ⌊y⌋₊ := by
  intro p hp
  rw [Nat.mem_primesBelow] at hp
  rw [Nat.mem_primesLE]
  refine ⟨?_, hp.2⟩
  have h1 := Nat.lt_ceil.mp hp.1
  exact Nat.le_floor h1.le

private theorem has_QE (y : ℝ) :
    ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ)⁻¹) =
      has_E y * ∏ p ∈ Nat.primesBelow ⌈y⌉₊, (1 - 1 / (p : ℝ)) := by
  rw [has_E, ← prod_sdiff (has_primes_subset y)]
  simp only [one_div]

private theorem has_E_pos (y : ℝ) : 0 < has_E y :=
  prod_pos fun _ hp => has_one_sub_inv_pos (Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1)

private theorem has_E_le_one (y : ℝ) : has_E y ≤ 1 := by
  refine prod_le_one₀ (fun p hp => (has_one_sub_inv_pos
    (Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1)).le) fun p hp => ?_
  have : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
  linarith

private theorem has_E_ge (y : ℝ) : 1 - ((⌊y⌋₊ : ℕ) : ℝ)⁻¹ ≤ has_E y := by
  have hsub : Nat.primesLE ⌊y⌋₊ \ Nat.primesBelow ⌈y⌉₊ ⊆ {⌊y⌋₊} := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hp
    rw [Nat.mem_primesLE] at h1
    rw [Nat.mem_primesBelow] at h2
    have h3 : ¬ p < ⌈y⌉₊ := fun h => h2 ⟨h, h1.2⟩
    have := Nat.floor_le_ceil y
    rw [mem_singleton]
    omega
  rcases subset_singleton_iff.mp hsub with h | h
  · rw [has_E, h, prod_empty]
    have : (0 : ℝ) ≤ ((⌊y⌋₊ : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    linarith
  · rw [has_E, h, prod_singleton]

private theorem has_E_tendsto : Tendsto has_E atTop (nhds 1) := by
  have hl : Tendsto (fun y : ℝ => 1 - ((⌊y⌋₊ : ℕ) : ℝ)⁻¹) atTop (nhds 1) := by
    have := ((tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (nhds 0)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop (α := ℝ))))
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds has_E_ge has_E_le_one

private theorem has_P_tendsto :
    Tendsto (fun y : ℝ => (∏ p ∈ Nat.primesBelow ⌈y⌉₊, (1 - 1 / (p : ℝ))) * Real.log y) atTop
      (nhds (Real.exp (-Real.eulerMascheroniConstant))) := by
  have h := has_Q_tendsto.div has_E_tendsto one_ne_zero
  rw [div_one] at h
  refine h.congr fun y => ?_
  simp only [Pi.div_apply]
  rw [has_QE]
  field_simp [(has_E_pos y).ne']

private theorem V_asymp (a : ℤ) (ha : Even a) (ha0 : a ≠ 0) :
    Tendsto (fun y : ℝ => Vf a y * Real.log y) atTop
      (nhds (Real.exp (-Real.eulerMascheroniConstant) / ca a)) := by
  obtain ⟨hca, hlim⟩ := ca_spec a ha ha0
  have h := has_P_tendsto.div hlim hca.ne'
  refine h.congr fun y => ?_
  simp only [Pi.div_apply]
  rw [← has_V_mul a ha y]
  field_simp [(has_caPartial_pos a ha y).ne']

/-! ### `H` -/

/-- `A(e) = g(e)/e` as an arithmetic function. -/
private def has_A (a : ℤ) : ArithmeticFunction ℝ := ⟨fun n => has_g a n / n, by simp⟩

/-- `B(k) = 1/k` as an arithmetic function. -/
private def has_B : ArithmeticFunction ℝ := ⟨fun n => 1 / (n : ℝ), by simp⟩

private theorem has_A_apply (a : ℤ) (n : ℕ) : has_A a n = has_F a n := rfl

private theorem has_B_apply (n : ℕ) : has_B n = 1 / (n : ℝ) := rfl

private theorem has_AB (a : ℤ) (n : ℕ) : (has_A a * has_B) n = has_f a n / n := by
  rw [← has_g_zeta, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, sum_div]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hx1, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hx
  have h1 : x.1 ≠ 0 := by rintro h; rw [h, zero_mul] at hx1; exact hn hx1.symm
  have h2 : x.2 ≠ 0 := by rintro h; rw [h, mul_zero] at hx1; exact hn hx1.symm
  rw [has_A_apply, has_B_apply, has_F, ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.zeta_apply, ite_eq_right h2, ← hx1]
  have h1' : (x.1 : ℝ) ≠ 0 := by exact_mod_cast h1
  have h2' : (x.2 : ℝ) ≠ 0 := by exact_mod_cast h2
  push_cast
  field_simp

private theorem has_prod_c (a : ℤ) {d : ℕ} (hd : d ≠ 0) :
    ∏ p ∈ d.primeFactors, has_c a p = if Nat.Coprime d a.natAbs then hf d else 0 := by
  by_cases h : Nat.Coprime d a.natAbs
  · rw [ite_eq_left h, hf]
    refine prod_congr rfl fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hna : ¬ p ∣ a.natAbs := fun hpa =>
      (Nat.Prime.coprime_iff_not_dvd hpp).mp (Nat.Coprime.coprime_dvd_left hpd h) hpa
    simp [has_c, hna]
  · rw [ite_eq_right h]
    obtain ⟨p, hp, hpd, hpa⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact prod_eq_zero (Nat.mem_primeFactors.mpr ⟨hp, hpd, hd⟩) (by simp [has_c, hpa])

private theorem has_Hf_eq (a : ℤ) (ξ : ℝ) :
    Hf a ξ = ∑ d ∈ Ioc 0 (⌈ξ⌉₊ - 1), has_f a d / d := by
  unfold Hf
  rw [sum_filter]
  have hsub : Ioc 0 (⌈ξ⌉₊ - 1) ⊆ range ⌈ξ⌉₊ := fun d hd => by
    rw [mem_Ioc] at hd; rw [mem_range]; omega
  refine Eq.trans (sum_subset hsub fun d hd hd' => ?_).symm (sum_congr rfl fun d hd => ?_)
  · have : d = 0 := by rw [mem_Ioc] at hd'; rw [mem_range] at hd; omega
    subst this
    simp
  · rw [mem_Ioc] at hd
    have hd' : (d : ℝ) < ξ := Nat.lt_ceil.mp (by omega)
    have hd0 : d ≠ 0 := by omega
    have hd0' : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
    rw [has_f_apply]
    by_cases hs : Squarefree d
    · rw [ite_eq_left hs, mul_div_cancel_left₀ _ hd0', has_prod_c a hd0]
      by_cases hc : Nat.Coprime d a.natAbs <;> simp [hd', hs, hc]
    · simp [hs]

private theorem has_sum_B (m : ℕ) : ∑ k ∈ Ioc 0 m, has_B k = (harmonic m : ℝ) := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  have : Ioc 0 m = Icc 1 m := by ext; simp only [mem_Ioc, mem_Icc]; omega
  rw [this]
  refine sum_congr rfl fun k _ => ?_
  rw [has_B_apply, one_div]

private theorem has_Hf_eq2 (a : ℤ) (ξ : ℝ) :
    Hf a ξ = ∑ e ∈ Ioc 0 (⌈ξ⌉₊ - 1), has_F a e * (harmonic ((⌈ξ⌉₊ - 1) / e) : ℝ) := by
  rw [has_Hf_eq]
  simp_rw [← has_AB]
  rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  simp_rw [has_sum_B, has_A_apply]

private theorem has_harm (ξ : ℝ) (hξ : 1 ≤ ξ) {e : ℕ} (he : e ∈ Ioc 0 (⌈ξ⌉₊ - 1)) :
    0 ≤ (harmonic ((⌈ξ⌉₊ - 1) / e) : ℝ) - (Real.log ξ - Real.log e) ∧
    (harmonic ((⌈ξ⌉₊ - 1) / e) : ℝ) - (Real.log ξ - Real.log e) ≤ 1 := by
  rw [mem_Ioc] at he
  have hc1 : 1 ≤ ⌈ξ⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  set M := ⌈ξ⌉₊ - 1 with hM
  set m := M / e with hm
  have hm1 : 1 ≤ m := Nat.div_pos he.2 he.1
  have hme : m * e ≤ M := Nat.div_mul_le_self M e
  have hme2 : M < m * e + e := Nat.lt_div_mul_add he.1
  have hMξ : (M : ℝ) < ξ := Nat.lt_ceil.mp (by omega)
  have hξM : ξ ≤ (M : ℝ) + 1 := by
    have := Nat.le_ceil ξ
    have h' : ((⌈ξ⌉₊ : ℕ) : ℝ) = (M : ℝ) + 1 := by
      rw [hM]; push_cast [Nat.cast_sub hc1]; ring
    linarith
  have he' : (0 : ℝ) < e := by exact_mod_cast he.1
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hlogdiv : Real.log ξ - Real.log e = Real.log (ξ / e) :=
    (Real.log_div (by linarith) he'.ne').symm
  rw [hlogdiv]
  constructor
  · have h1 := log_add_one_le_harmonic m
    have h2 : Real.log (ξ / e) ≤ Real.log ((m + 1 : ℕ) : ℝ) := by
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_iff₀ he']
      have : ((M + 1 : ℕ) : ℝ) ≤ ((m * e + e : ℕ) : ℝ) := by exact_mod_cast hme2
      push_cast at this ⊢
      nlinarith
    linarith
  · have h1 := harmonic_le_one_add_log m
    have h2 : Real.log m ≤ Real.log (ξ / e) := by
      refine Real.log_le_log (by linarith) ?_
      rw [le_div_iff₀ he']
      have : ((m * e : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hme
      push_cast at this
      linarith
    linarith

private theorem H_asymp (a : ℤ) (ha : Even a) (ha0 : a ≠ 0) :
    ∃ C : ℝ, ∀ ξ : ℝ, 1 ≤ ξ → |Hf a ξ - ca a * Real.log ξ| ≤ C := by
  have hFs := has_F_summable a ha ha0
  have hLs := has_L_summable a ha ha0
  have hF : Summable (has_F a) := hFs.of_norm
  refine ⟨(∑' n, ‖has_F a n‖) + 2 * ∑' n, has_L a n, fun ξ hξ => ?_⟩
  rw [has_Hf_eq2, has_ca_eq a ha ha0]
  have hc1 : 1 ≤ ⌈ξ⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  set M := ⌈ξ⌉₊ - 1 with hM
  set S := ∑' n, has_F a n with hS
  set θ : ℕ → ℝ := fun e => (harmonic (M / e) : ℝ) - (Real.log ξ - Real.log e) with hθ
  have hsplit : ∑ e ∈ Ioc 0 M, has_F a e * (harmonic (M / e) : ℝ) - S * Real.log ξ
      = ∑ e ∈ Ioc 0 M, has_F a e * θ e - ∑ e ∈ Ioc 0 M, has_F a e * Real.log e
        + (∑ e ∈ Ioc 0 M, has_F a e - S) * Real.log ξ := by
    simp only [hθ, mul_sub, sum_sub_distrib, sub_mul, sum_mul]; ring
  rw [hsplit]
  have b1 : |∑ e ∈ Ioc 0 M, has_F a e * θ e| ≤ ∑' n, ‖has_F a n‖ := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (sum_le_sum fun e he => ?_) (hFs.sum_le_tsum _ (fun i _ => norm_nonneg _))
    obtain ⟨h0, h1⟩ := has_harm ξ hξ he
    rw [abs_mul, Real.norm_eq_abs]
    have : |θ e| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc |has_F a e| * |θ e| ≤ |has_F a e| * 1 := by gcongr
      _ = _ := mul_one _
  have b2 : |∑ e ∈ Ioc 0 M, has_F a e * Real.log e| ≤ ∑' n, has_L a n := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (sum_le_sum fun e he => le_of_eq ?_)
      (hLs.sum_le_tsum _ (fun i _ => has_L_nonneg a i))
    rw [abs_mul, has_F, abs_div, Nat.abs_cast, abs_of_nonneg (Real.log_natCast_nonneg e), has_L]
    ring
  have b3 : |(∑ e ∈ Ioc 0 M, has_F a e - S) * Real.log ξ| ≤ ∑' n, has_L a n := by
    have hr : ∑ e ∈ Ioc 0 M, has_F a e = ∑ e ∈ range (M + 1), has_F a e := by
      refine sum_subset (fun d hd => ?_) (fun d hd hd' => ?_)
      · rw [mem_Ioc] at hd; rw [mem_range]; omega
      · have : d = 0 := by rw [mem_Ioc] at hd'; rw [mem_range] at hd; omega
        rw [this, has_F_zero]
    have ht := hF.sum_add_tsum_nat_add (M + 1)
    rw [hr, hS, ← ht, sub_add_cancel_left, abs_mul, abs_neg,
      abs_of_nonneg (Real.log_nonneg hξ)]
    have hFt : Summable (fun i => ‖has_F a (i + (M + 1))‖) := (summable_nat_add_iff (M + 1)).mpr hFs
    have hLt : Summable (fun i => has_L a (i + (M + 1))) := (summable_nat_add_iff (M + 1)).mpr hLs
    have hξM : ξ ≤ (M : ℝ) + 1 := by
      have := Nat.le_ceil ξ
      have h' : ((⌈ξ⌉₊ : ℕ) : ℝ) = (M : ℝ) + 1 := by
        rw [hM]; push_cast [Nat.cast_sub hc1]; ring
      linarith
    calc |∑' i, has_F a (i + (M + 1))| * Real.log ξ
        ≤ (∑' i, ‖has_F a (i + (M + 1))‖) * Real.log ξ := by
          gcongr
          · exact Real.log_nonneg hξ
          · rw [← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm hFt
      _ = ∑' i, ‖has_F a (i + (M + 1))‖ * Real.log ξ := tsum_mul_right.symm
      _ ≤ ∑' i, has_L a (i + (M + 1)) := by
          refine Summable.tsum_le_tsum (fun i => ?_) (hFt.mul_right _) hLt
          have hi : ξ ≤ ((i + (M + 1) : ℕ) : ℝ) := by
            push_cast; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
          have hlog : Real.log ξ ≤ Real.log ((i + (M + 1) : ℕ) : ℝ) :=
            Real.log_le_log (by linarith) hi
          rw [Real.norm_eq_abs, has_F, abs_div, Nat.abs_cast, has_L]
          have hpos : (0 : ℝ) < ((i + (M + 1) : ℕ) : ℝ) := by linarith
          rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc]
          gcongr
      _ ≤ ∑' n, has_L a n := by
          rw [← hLs.sum_add_tsum_nat_add (M + 1)]
          have := sum_nonneg (fun i (_ : i ∈ range (M + 1)) => has_L_nonneg a i)
          linarith
  have e1 := abs_le.mp b1
  have e2 := abs_le.mp b2
  have e3 := abs_le.mp b3
  rw [abs_le]
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

end SingularConstant

section SelbergDenominator

open Real Finset Filter


/-! ### Basic facts about `hf`, `sievePrimes` and `Pz` -/

private lemma glow_hf_nonneg (d : ℕ) : 0 ≤ hf d := by
  unfold hf
  apply Finset.prod_nonneg
  intro p hp
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have : (0:ℝ) ≤ (p:ℝ) - 2 := by linarith
  positivity

private lemma glow_hf_one : hf 1 = 1 := by simp [hf]

private lemma glow_hf_prime {p : ℕ} (hp : p.Prime) : hf p = 1 / ((p:ℝ) - 2) := by
  simp [hf, hp.primeFactors]

private lemma glow_hf_prod {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    hf (∏ p ∈ t, p) = ∏ p ∈ t, 1 / ((p:ℝ) - 2) := by
  simp only [hf, Nat.primeFactors_prod ht]

private lemma glow_hf_mul {m n : ℕ} (h : Nat.Coprime m n) : hf (m * n) = hf m * hf n := by
  unfold hf
  rw [Nat.Coprime.primeFactors_mul h, Finset.prod_union h.disjoint_primeFactors]

private lemma glow_mem_sievePrimes {a : ℤ} {y : ℝ} {p : ℕ} :
    p ∈ sievePrimes a y ↔ p.Prime ∧ ¬ (p:ℤ) ∣ a ∧ (p:ℝ) < y := by
  unfold sievePrimes
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨h1, h2, h3⟩
    exact ⟨Nat.lt_ceil.2 h3, h1, h2, h3⟩

private lemma glow_sieve_prime {a : ℤ} {y : ℝ} {p : ℕ} (hp : p ∈ sievePrimes a y) : p.Prime :=
  (glow_mem_sievePrimes.1 hp).1

private lemma glow_sieve_three {a : ℤ} (ha : Even a) {y : ℝ} {p : ℕ} (hp : p ∈ sievePrimes a y) :
    (3:ℝ) ≤ p := by
  obtain ⟨hpr, hpa, -⟩ := glow_mem_sievePrimes.1 hp
  have h2 := hpr.two_le
  have hne : p ≠ 2 := by
    rintro rfl
    exact hpa (by exact_mod_cast even_iff_two_dvd.mp ha)
  have : 3 ≤ p := by omega
  exact_mod_cast this

private lemma glow_primeFactors_Pz (a : ℤ) (y : ℝ) : (Pz a y).primeFactors = sievePrimes a y :=
  Nat.primeFactors_prod (fun _ hp => glow_sieve_prime hp)

private lemma glow_Pz_ne_zero (a : ℤ) (y : ℝ) : Pz a y ≠ 0 :=
  Finset.prod_ne_zero_iff.2 (fun _ hp => (glow_sieve_prime hp).ne_zero)

private lemma glow_Pz_sqfree (a : ℤ) (y : ℝ) : Squarefree (Pz a y) := by
  have h := Nat.squarefree_prod_primeFactors (Pz a y)
  rwa [glow_primeFactors_Pz] at h

private lemma glow_dvd_Pz_iff {a : ℤ} {y : ℝ} {d : ℕ} :
    d ∣ Pz a y ↔ Squarefree d ∧ d.primeFactors ⊆ sievePrimes a y := by
  constructor
  · intro h
    refine ⟨(glow_Pz_sqfree a y).squarefree_of_dvd h, ?_⟩
    rw [← glow_primeFactors_Pz a y]
    exact Nat.primeFactors_mono h (glow_Pz_ne_zero a y)
  · rintro ⟨hsq, hsub⟩
    have h := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hsub
    rwa [Nat.prod_primeFactors_of_squarefree hsq] at h

private lemma glow_not_dvd_of_coprime {a : ℤ} {d p : ℕ} (hp : p.Prime) (hpd : p ∣ d)
    (hcop : Nat.Coprime d a.natAbs) : ¬ (p:ℤ) ∣ a := by
  intro hpa
  exact (Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.Coprime.coprime_dvd_left hpd hcop)
    (Int.natCast_dvd.1 hpa)

private theorem Gf_eq_Hf (a : ℤ) (y ξ : ℝ) (h : ξ ≤ y) : Gf a y ξ = Hf a ξ := by
  unfold Gf Hf
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_range]
  constructor
  · rintro ⟨⟨hd, -⟩, hdξ⟩
    obtain ⟨hsq, hsub⟩ := glow_dvd_Pz_iff.1 hd
    refine ⟨Nat.lt_ceil.2 hdξ, hdξ, hsq, ?_⟩
    apply Nat.coprime_of_dvd
    intro p hp hpd hpa
    have hmem := hsub (Nat.mem_primeFactors.2 ⟨hp, hpd, hsq.ne_zero⟩)
    exact (glow_mem_sievePrimes.1 hmem).2.1 (Int.natCast_dvd.2 hpa)
  · rintro ⟨-, hdξ, hsq, hcop⟩
    refine ⟨⟨glow_dvd_Pz_iff.2 ⟨hsq, ?_⟩, glow_Pz_ne_zero a y⟩, hdξ⟩
    intro p hp
    obtain ⟨hpr, hpd, hd0⟩ := Nat.mem_primeFactors.1 hp
    refine glow_mem_sievePrimes.2 ⟨hpr, glow_not_dvd_of_coprime hpr hpd hcop, ?_⟩
    have : (p:ℝ) ≤ d := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hpd
    linarith

private theorem Gf_mono (a : ℤ) (y : ℝ) : Monotone (Gf a y) := by
  intro ξ₁ ξ₂ h
  unfold Gf
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro d
    simp only [Finset.mem_filter]
    rintro ⟨h1, h2⟩
    exact ⟨h1, lt_of_lt_of_le h2 h⟩
  · intro d _ _
    exact glow_hf_nonneg d

private theorem one_le_Gf (a : ℤ) (y ξ : ℝ) (h : 1 < ξ) : 1 ≤ Gf a y ξ := by
  unfold Gf
  have hmem : 1 ∈ (Pz a y).divisors.filter (fun d : ℕ => (d : ℝ) < ξ) := by
    simp [glow_Pz_ne_zero, h]
  calc (1:ℝ) = hf 1 := glow_hf_one.symm
    _ ≤ _ := Finset.single_le_sum (fun d _ => glow_hf_nonneg d) hmem

/-! ### Sums over the divisors of `Pz` -/

private lemma glow_sum_divisors_Pz (a : ℤ) (y : ℝ) (F : ℕ → ℝ) :
    ∑ d ∈ (Pz a y).divisors, F d = ∑ t ∈ (sievePrimes a y).powerset, F (∏ p ∈ t, p) := by
  symm
  apply Finset.sum_nbij' (fun t => ∏ p ∈ t, p) (fun d => d.primeFactors)
  · intro t ht
    rw [Finset.mem_powerset] at ht
    rw [Nat.mem_divisors]
    exact ⟨Finset.prod_dvd_prod_of_subset _ _ _ ht, glow_Pz_ne_zero a y⟩
  · intro d hd
    rw [Nat.mem_divisors] at hd
    rw [Finset.mem_powerset]
    exact (glow_dvd_Pz_iff.1 hd.1).2
  · intro t ht
    rw [Finset.mem_powerset] at ht
    exact Nat.primeFactors_prod (fun p hp => glow_sieve_prime (ht hp))
  · intro d hd
    rw [Nat.mem_divisors] at hd
    exact Nat.prod_primeFactors_of_squarefree (glow_dvd_Pz_iff.1 hd.1).1
  · intro t _
    rfl

private lemma glow_sum_hf_rpow (a : ℤ) (y η : ℝ) :
    ∑ d ∈ (Pz a y).divisors, hf d * (d:ℝ) ^ η =
      ∏ p ∈ sievePrimes a y, (1 + (p:ℝ) ^ η / ((p:ℝ) - 2)) := by
  rw [glow_sum_divisors_Pz, Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.mem_powerset] at ht
  have hpr : ∀ p ∈ t, p.Prime := fun p hp => glow_sieve_prime (ht hp)
  rw [glow_hf_prod hpr, Nat.cast_prod,
    ← Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p), ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  ring

private lemma glow_V_mul (a : ℤ) (ha : Even a) (y η : ℝ) :
    Vf a y * ∏ p ∈ sievePrimes a y, (1 + (p:ℝ) ^ η / ((p:ℝ) - 2)) =
      ∏ p ∈ sievePrimes a y, (1 + ((p:ℝ) ^ η - 1) / ((p:ℝ) - 1)) := by
  unfold Vf
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have h3 := glow_sieve_three ha hp
  have h1 : (p:ℝ) - 1 ≠ 0 := by linarith
  have h2 : (p:ℝ) - 2 ≠ 0 := by linarith
  field_simp
  ring

private lemma glow_VW (a : ℤ) (ha : Even a) (y : ℝ) :
    Vf a y * ∑ d ∈ (Pz a y).divisors, hf d = 1 := by
  have h1 := glow_sum_hf_rpow a y 0
  have h2 := glow_V_mul a ha y 0
  simp only [Real.rpow_zero, mul_one, sub_self, zero_div, add_zero,
    Finset.prod_const_one] at h1 h2
  rw [h1, h2]

private lemma glow_V_nonneg (a : ℤ) (ha : Even a) (y : ℝ) : 0 ≤ Vf a y := by
  unfold Vf
  apply Finset.prod_nonneg
  intro p hp
  have h3 := glow_sieve_three ha hp
  rw [sub_nonneg, div_le_one (by linarith)]
  linarith

private theorem VG_le_one (a : ℤ) (ha : Even a) (y ξ : ℝ) : Vf a y * Gf a y ξ ≤ 1 := by
  rw [← glow_VW a ha y]
  apply mul_le_mul_of_nonneg_left _ (glow_V_nonneg a ha y)
  unfold Gf
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun d _ _ => glow_hf_nonneg d)

/-! ### Rankin's trick -/

private lemma glow_rankin (a : ℤ) (ha : Even a) (y ξ η : ℝ) (hξ : 0 < ξ) (hη : 0 ≤ η) :
    1 - Vf a y * Gf a y ξ ≤
      (ξ ^ η)⁻¹ * ∏ p ∈ sievePrimes a y, (1 + ((p:ℝ) ^ η - 1) / ((p:ℝ) - 1)) := by
  have hW := glow_VW a ha y
  have hV := glow_V_nonneg a ha y
  have key : ∑ d ∈ (Pz a y).divisors, hf d - Gf a y ξ ≤
      (ξ ^ η)⁻¹ * ∑ d ∈ (Pz a y).divisors, hf d * (d:ℝ) ^ η := by
    unfold Gf
    rw [← Finset.sum_filter_add_sum_filter_not (Pz a y).divisors (fun d : ℕ => (d:ℝ) < ξ)
      (fun d => hf d), add_sub_cancel_left, Finset.mul_sum]
    calc ∑ d ∈ (Pz a y).divisors.filter (fun d : ℕ => ¬ (d:ℝ) < ξ), hf d
        ≤ ∑ d ∈ (Pz a y).divisors.filter (fun d : ℕ => ¬ (d:ℝ) < ξ),
            (ξ ^ η)⁻¹ * (hf d * (d:ℝ) ^ η) := by
          apply Finset.sum_le_sum
          intro d hd
          rw [Finset.mem_filter, not_lt] at hd
          have h1 : ξ ^ η ≤ (d:ℝ) ^ η := Real.rpow_le_rpow hξ.le hd.2 hη
          have h2 : 0 < ξ ^ η := Real.rpow_pos_of_pos hξ η
          have h3 := glow_hf_nonneg d
          have h4 : 1 ≤ (ξ ^ η)⁻¹ * (d:ℝ) ^ η := by
            rw [inv_mul_eq_div, one_le_div h2]; exact h1
          calc hf d = hf d * 1 := (mul_one _).symm
            _ ≤ hf d * ((ξ ^ η)⁻¹ * (d:ℝ) ^ η) := mul_le_mul_of_nonneg_left h4 h3
            _ = _ := by ring
      _ ≤ ∑ d ∈ (Pz a y).divisors, (ξ ^ η)⁻¹ * (hf d * (d:ℝ) ^ η) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro d _ _
          have := glow_hf_nonneg d
          have := Real.rpow_pos_of_pos hξ η
          positivity
  calc 1 - Vf a y * Gf a y ξ = Vf a y * (∑ d ∈ (Pz a y).divisors, hf d - Gf a y ξ) := by
        rw [mul_sub, hW]
    _ ≤ Vf a y * ((ξ ^ η)⁻¹ * ∑ d ∈ (Pz a y).divisors, hf d * (d:ℝ) ^ η) :=
        mul_le_mul_of_nonneg_left key hV
    _ = (ξ ^ η)⁻¹ * (Vf a y * ∑ d ∈ (Pz a y).divisors, hf d * (d:ℝ) ^ η) := by ring
    _ = _ := by rw [glow_sum_hf_rpow, glow_V_mul a ha]

private lemma glow_rankin_exp (a : ℤ) (ha : Even a) (y ξ η : ℝ) (hξ : 0 < ξ) (hη : 0 ≤ η) :
    1 - Vf a y * Gf a y ξ ≤
      Real.exp (-(η * Real.log ξ) + ∑ p ∈ sievePrimes a y, ((p:ℝ) ^ η - 1) / ((p:ℝ) - 1)) := by
  refine (glow_rankin a ha y ξ η hξ hη).trans ?_
  rw [Real.exp_add, Real.exp_neg, Real.rpow_def_of_pos hξ, mul_comm (Real.log ξ) η]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc ∏ p ∈ sievePrimes a y, (1 + ((p:ℝ) ^ η - 1) / ((p:ℝ) - 1))
      ≤ ∏ p ∈ sievePrimes a y, Real.exp (((p:ℝ) ^ η - 1) / ((p:ℝ) - 1)) := by
        apply Finset.prod_le_prod₀
        · intro p hp
          have h3 := glow_sieve_three ha hp
          have : 1 ≤ (p:ℝ) ^ η := Real.one_le_rpow (by linarith) hη
          have : 0 ≤ ((p:ℝ) ^ η - 1) / ((p:ℝ) - 1) := div_nonneg (by linarith) (by linarith)
          linarith
        · intro p _
          linarith [Real.add_one_le_exp (((p:ℝ) ^ η - 1) / ((p:ℝ) - 1))]
    _ = Real.exp (∑ p ∈ sievePrimes a y, ((p:ℝ) ^ η - 1) / ((p:ℝ) - 1)) :=
        (Real.exp_sum _ _).symm

private lemma glow_exp_convex {c t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (c * t) ≤ 1 + t * (Real.exp c - 1) := by
  have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ c) (sub_nonneg.2 ht1) ht0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  rw [mul_comm]
  linarith

/-! ### Mertens-type bounds -/

open ArithmeticFunction in
/-- Mertens' first theorem for primes (bounded error). -/
private lemma glow_mertens1 : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    |(∑ p ∈ n.primesLE, Real.log p / (p : ℝ)) - Real.log n| ≤ C := by
  obtain ⟨K, hK⟩ := Chebyshev.exists_abs_sum_residueClass_div_sub_log_le (q := 1) 1 isUnit_one
  have hS := vonMangoldt.summable_residueClass_non_primes_div (1 : ZMod 1)
  simp only [Nat.totient_one, Nat.cast_one, div_one, vonMangoldt.residueClass,
    Set.indicator_apply, Set.mem_ofPred_eq, Subsingleton.elim (_ : ZMod 1) 1, ite_true] at hK
  simp only [vonMangoldt.residueClass, Set.indicator_apply, Set.mem_ofPred_eq,
    Subsingleton.elim (_ : ZMod 1) 1, ite_true] at hS
  let r (n : ℕ) := (if n.Prime then 0 else vonMangoldt n) / (n : ℝ)
  have hr (n : ℕ) : 0 ≤ r n := by
    apply div_nonneg _ (Nat.cast_nonneg n)
    split_ifs <;> simp [vonMangoldt_nonneg]
  refine ⟨K + ∑' n, r n, fun n hn ↦ ?_⟩
  have h := hK n (by exact_mod_cast hn)
  rw [Nat.floor_natCast] at h
  have hsum : (∑ p ∈ n.primesLE, Real.log p / (p : ℝ)) =
      (∑ p ∈ Ioc 0 n, vonMangoldt p / (p : ℝ)) - ∑ p ∈ Ioc 0 n, r p := by
    rw [Nat.primesLE_eq_filter_Ioc_zero, sum_filter, ← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    by_cases hp : p.Prime <;> simp [r, hp, vonMangoldt_apply_prime]
  rw [hsum, sub_right_comm]
  exact (abs_sub _ _).trans (add_le_add h
    (by rw [abs_of_nonneg (sum_nonneg fun p _ ↦ hr p)]; exact hS.sum_le_tsum _ fun p _ ↦ hr p))

private lemma glow_log_div_pred_sub_le {x : ℝ} (hx : 2 ≤ x) :
    Real.log x / (x - 1) - Real.log x / x ≤ 4 * x ^ (-(3/2:ℝ)) := by
  have hx0 : 0 < x := by linarith
  have hx1 : x - 1 ≠ 0 := by intro h; linarith
  have hlog : Real.log x ≤ x ^ (1/2:ℝ) / (1/2) := Real.log_le_rpow_div hx0.le (by norm_num)
  have hpow : x ^ (1/2:ℝ) = x ^ (-(3/2:ℝ)) * x ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx0]; norm_num
  have hs : 0 < x ^ (-(3/2:ℝ)) := Real.rpow_pos_of_pos hx0 _
  set s := x ^ (-(3/2:ℝ))
  have eq : Real.log x / (x - 1) - Real.log x / x = Real.log x / (x * (x - 1)) := by
    field_simp
    ring
  rw [eq, div_le_iff₀ (by nlinarith)]
  have h2 : Real.log x ≤ 2 * (s * x ^ 2) := by rw [← hpow]; linarith
  nlinarith [mul_nonneg (mul_nonneg hs.le hx0.le) (sub_nonneg.2 hx)]

private lemma glow_K2 : ∃ K₂ : ℝ, 0 ≤ K₂ ∧ ∀ s : Finset ℕ, (∀ p ∈ s, 2 ≤ p) →
    ∑ p ∈ s, (Real.log p / ((p:ℝ) - 1) - Real.log p / p) ≤ K₂ := by
  have hsum : Summable (fun n : ℕ => (n:ℝ) ^ (-(3/2:ℝ))) := Real.summable_nat_rpow.2 (by norm_num)
  refine ⟨4 * ∑' n : ℕ, (n:ℝ) ^ (-(3/2:ℝ)),
    mul_nonneg (by norm_num) (tsum_nonneg fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _),
    fun s hs => ?_⟩
  calc ∑ p ∈ s, (Real.log p / ((p:ℝ) - 1) - Real.log p / p)
      ≤ ∑ p ∈ s, 4 * (p:ℝ) ^ (-(3/2:ℝ)) :=
        Finset.sum_le_sum (fun p hp => glow_log_div_pred_sub_le (by exact_mod_cast hs p hp))
    _ = 4 * ∑ p ∈ s, (p:ℝ) ^ (-(3/2:ℝ)) := by rw [Finset.mul_sum]
    _ ≤ 4 * ∑' n : ℕ, (n:ℝ) ^ (-(3/2:ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact hsum.sum_le_tsum s (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)

private lemma glow_K3 (a : ℤ) : ∃ K₃ : ℝ, 0 ≤ K₃ ∧ ∀ q : ℕ, 1 ≤ q →
    ∑ p ∈ sievePrimes a q, Real.log p / ((p:ℝ) - 1) ≤ Real.log q + K₃ := by
  obtain ⟨K, hK⟩ := glow_mertens1
  obtain ⟨K₂, hK₂0, hK₂⟩ := glow_K2
  refine ⟨max K 0 + K₂, by positivity, fun q hq => ?_⟩
  have hsub : sievePrimes a q ⊆ q.primesLE := by
    intro p hp
    obtain ⟨hpr, -, hpq⟩ := glow_mem_sievePrimes.1 hp
    rw [Nat.mem_primesLE]
    exact ⟨by exact_mod_cast hpq.le, hpr⟩
  have h1 : ∑ p ∈ sievePrimes a q, Real.log p / (p:ℝ) ≤ ∑ p ∈ q.primesLE, Real.log p / (p:ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p))
  have h2 := (abs_le.1 (hK q hq)).2
  have h3 := hK₂ (sievePrimes a q) (fun p hp => (glow_sieve_prime hp).two_le)
  rw [Finset.sum_sub_distrib] at h3
  linarith [le_max_left K 0]

/-! ### Part (iii): Rankin -/

private lemma glow_part3 (a : ℤ) (ha : Even a) (K₃ : ℝ) (hK₃0 : 0 ≤ K₃)
    (hK₃ : ∀ q : ℕ, 1 ≤ q →
      ∑ p ∈ sievePrimes a q, Real.log p / ((p:ℝ) - 1) ≤ Real.log q + K₃)
    (q : ℕ) (hq : 2 ≤ q) (ε : ℝ) (hε : (Real.exp 3 - 1) * K₃ ≤ ε * Real.log q)
    (ξ : ℝ) (hξ : 0 < ξ) (c : ℝ) (hc0 : 0 < c) (hc3 : c ≤ 3) :
    1 - Real.exp (Real.exp c - 1 + ε - c * (Real.log ξ / Real.log q)) ≤ Vf a q * Gf a q ξ := by
  have hL : 0 < Real.log q := Real.log_pos (Nat.one_lt_cast.2 (by omega))
  set L := Real.log q with hLdef
  have hη : 0 ≤ c / L := div_nonneg hc0.le hL.le
  have h := glow_rankin_exp a ha q ξ (c / L) hξ hη
  have hec : 0 ≤ Real.exp c - 1 := by linarith [Real.add_one_le_exp c]
  have hterm : ∀ p ∈ sievePrimes a q, ((p:ℝ) ^ (c / L) - 1) / ((p:ℝ) - 1) ≤
      (Real.exp c - 1) / L * (Real.log p / ((p:ℝ) - 1)) := by
    intro p hp
    have h3 := glow_sieve_three ha hp
    have hpq : (p:ℝ) < q := (glow_mem_sievePrimes.1 hp).2.2
    have hp0 : (0:ℝ) < p := by linarith
    have hlp : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    have hlpq : Real.log p ≤ L := Real.log_le_log hp0 hpq.le
    have ht1 : Real.log p / L ≤ 1 := (div_le_one hL).2 hlpq
    have hconv := glow_exp_convex (c := c) (div_nonneg hlp hL.le) ht1
    have hrp : (p:ℝ) ^ (c / L) = Real.exp (c * (Real.log p / L)) := by
      rw [Real.rpow_def_of_pos hp0]; ring_nf
    rw [hrp]
    calc (Real.exp (c * (Real.log p / L)) - 1) / ((p:ℝ) - 1)
        ≤ (Real.log p / L * (Real.exp c - 1)) / ((p:ℝ) - 1) :=
          div_le_div_of_nonneg_right (by linarith) (by linarith)
      _ = _ := by ring
  have hsum : ∑ p ∈ sievePrimes a q, ((p:ℝ) ^ (c / L) - 1) / ((p:ℝ) - 1) ≤
      Real.exp c - 1 + ε := by
    calc _ ≤ ∑ p ∈ sievePrimes a q, (Real.exp c - 1) / L * (Real.log p / ((p:ℝ) - 1)) :=
          Finset.sum_le_sum hterm
      _ = (Real.exp c - 1) / L * ∑ p ∈ sievePrimes a q, Real.log p / ((p:ℝ) - 1) := by
          rw [Finset.mul_sum]
      _ ≤ (Real.exp c - 1) / L * (L + K₃) :=
          mul_le_mul_of_nonneg_left (hK₃ q (by omega)) (div_nonneg hec hL.le)
      _ = (Real.exp c - 1) + (Real.exp c - 1) * K₃ / L := by
          field_simp
      _ ≤ Real.exp c - 1 + ε := by
          have h1 : (Real.exp c - 1) * K₃ ≤ (Real.exp 3 - 1) * K₃ := by
            apply mul_le_mul_of_nonneg_right _ hK₃0
            linarith [Real.exp_le_exp.2 hc3]
          have h2 : (Real.exp c - 1) * K₃ / L ≤ ε := by
            rw [div_le_iff₀ hL]; linarith
          linarith
  have hexp : Real.exp (-(c / L * Real.log ξ) +
      ∑ p ∈ sievePrimes a q, ((p:ℝ) ^ (c / L) - 1) / ((p:ℝ) - 1)) ≤
      Real.exp (Real.exp c - 1 + ε - c * (Real.log ξ / L)) := by
    apply Real.exp_le_exp.2
    have : c / L * Real.log ξ = c * (Real.log ξ / L) := by ring
    linarith
  linarith

/-! ### Part (ii): the Buchstab-type lower bound for `G` -/

private lemma glow_sum_union_le {s t : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h0 : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg (fun x _ => hf x)
  linarith

private lemma glow_sum_biUnion_le {s : Finset ℕ} {t : ℕ → Finset ℕ} {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f
    x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (glow_sum_union_le hf).trans (by linarith)

/-- Every squarefree `d < ξ` coprime to `a` either divides `Pz a q` or is `p * d'` with
`q ≤ p ≤ ξ` prime and `d' < ξ / p`. -/
private lemma glow_H_le (a : ℤ) (q : ℕ) (ξ : ℝ) :
    Hf a ξ ≤ Gf a q ξ + ∑ p ∈ (⌊ξ⌋₊.primesLE).filter (fun p => q ≤ p), hf p * Hf a (ξ / p) := by
  set D : ℝ → Finset ℕ := fun t => (range ⌈t⌉₊).filter
    (fun d : ℕ => (d : ℝ) < t ∧ Squarefree d ∧ Nat.Coprime d a.natAbs) with hD
  set Dg := (Pz a q).divisors.filter (fun d : ℕ => (d : ℝ) < ξ) with hDg
  set T := (⌊ξ⌋₊.primesLE).filter (fun p => q ≤ p) with hT
  set B := T.biUnion (fun p => ((D (ξ / p)).filter (fun d => ¬ p ∣ d)).image (fun d => p * d))
    with hB
  have hsub : D ξ ⊆ Dg ∪ B := by
    intro d hd
    simp only [hD, Finset.mem_filter, Finset.mem_range] at hd
    obtain ⟨-, hdξ, hsq, hcop⟩ := hd
    by_cases hall : ∀ p ∈ d.primeFactors, p < q
    · apply Finset.mem_union_left
      simp only [hDg, Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨glow_dvd_Pz_iff.2 ⟨hsq, ?_⟩, glow_Pz_ne_zero _ _⟩, hdξ⟩
      intro p hp
      obtain ⟨hpr, hpd, -⟩ := Nat.mem_primeFactors.1 hp
      exact glow_mem_sievePrimes.2 ⟨hpr, glow_not_dvd_of_coprime hpr hpd hcop,
        by exact_mod_cast hall p hp⟩
    · push Not at hall
      obtain ⟨p, hp, hqp⟩ := hall
      obtain ⟨hpr, hpd, hd0⟩ := Nat.mem_primeFactors.1 hp
      apply Finset.mem_union_right
      simp only [hB, Finset.mem_biUnion, Finset.mem_image]
      have hdle : d ≤ ⌊ξ⌋₊ := Nat.le_floor hdξ.le
      have hple : p ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hpd
      refine ⟨p, ?_, d / p, ?_, Nat.mul_div_cancel' hpd⟩
      · simp only [hT, Finset.mem_filter, Nat.mem_primesLE]
        exact ⟨⟨hple.trans hdle, hpr⟩, hqp⟩
      · simp only [hD, Finset.mem_filter, Finset.mem_range]
        have hp0 : (0:ℝ) < p := by exact_mod_cast hpr.pos
        have hcast : ((d / p : ℕ) : ℝ) = (d:ℝ) / p := Nat.cast_div hpd hp0.ne'
        have hlt : ((d / p : ℕ) : ℝ) < ξ / p := by
          rw [hcast]; exact div_lt_div_of_pos_right hdξ hp0
        refine ⟨⟨Nat.lt_ceil.2 hlt, hlt, hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hpd),
          Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hpd) hcop⟩, ?_⟩
        intro hpp
        have hpp' : p * p ∣ d := by
          have := Nat.mul_dvd_mul_left p hpp
          rwa [Nat.mul_div_cancel' hpd] at this
        exact hpr.one_lt.ne' (Nat.isUnit_iff.1 (hsq p hpp'))
  have hnn : ∀ x, 0 ≤ hf x := glow_hf_nonneg
  have himg : ∀ p ∈ T, ∑ x ∈ ((D (ξ / p)).filter (fun d => ¬ p ∣ d)).image (fun d => p * d), hf x
      ≤ hf p * Hf a (ξ / p) := by
    intro p hp
    simp only [hT, Finset.mem_filter, Nat.mem_primesLE] at hp
    have hpr := hp.1.2
    rw [Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hpr.pos hxy)]
    calc ∑ x ∈ (D (ξ / p)).filter (fun d => ¬ p ∣ d), hf (p * x)
        = ∑ x ∈ (D (ξ / p)).filter (fun d => ¬ p ∣ d), hf p * hf x := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [Finset.mem_filter] at hx
          exact glow_hf_mul ((Nat.Prime.coprime_iff_not_dvd hpr).2 hx.2)
      _ = hf p * ∑ x ∈ (D (ξ / p)).filter (fun d => ¬ p ∣ d), hf x := by rw [Finset.mul_sum]
      _ ≤ hf p * ∑ x ∈ D (ξ / p), hf x :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) (fun x _ _ => hnn x)) (hnn p)
      _ = hf p * Hf a (ξ / p) := rfl
  calc Hf a ξ = ∑ d ∈ D ξ, hf d := rfl
    _ ≤ ∑ d ∈ Dg ∪ B, hf d := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => hnn d)
    _ ≤ ∑ d ∈ Dg, hf d + ∑ d ∈ B, hf d := glow_sum_union_le hnn
    _ ≤ Gf a q ξ + ∑ p ∈ T, hf p * Hf a (ξ / p) := by
        apply add_le_add le_rfl
        exact (glow_sum_biUnion_le hnn).trans (Finset.sum_le_sum himg)

private lemma glow_T_sum_le (a : ℤ) (ca C₁ : ℝ) (hca : 0 < ca)
    (hC₁ : ∀ ξ, 1 ≤ ξ → |Hf a ξ - ca * Real.log ξ| ≤ C₁) (q : ℕ) (hq : 3 ≤ q) (ξ : ℝ) :
    ∑ p ∈ (⌊ξ⌋₊.primesLE).filter (fun p => q ≤ p), hf p * Hf a (ξ / p) ≤
      (1 + 2 / ((q:ℝ) - 2)) *
        (ca * (Real.log ξ * ∑ p ∈ (⌊ξ⌋₊.primesLE).filter (fun p => q ≤ p), 1 / (p:ℝ)
          - ∑ p ∈ (⌊ξ⌋₊.primesLE).filter (fun p => q ≤ p), Real.log p / (p:ℝ))
        + C₁ * ∑ p ∈ (⌊ξ⌋₊.primesLE).filter (fun p => q ≤ p), 1 / (p:ℝ)) := by
  set T := (⌊ξ⌋₊.primesLE).filter (fun p => q ≤ p) with hT
  set r := 2 / ((q:ℝ) - 2) with hr
  have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hr0 : 0 ≤ r := div_nonneg (by norm_num) (by linarith)
  have hC0 : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 1 le_rfl)
  have hrhs : (1 + r) * (ca * (Real.log ξ * ∑ p ∈ T, 1 / (p:ℝ) - ∑ p ∈ T, Real.log p / (p:ℝ))
      + C₁ * ∑ p ∈ T, 1 / (p:ℝ))
      = ∑ p ∈ T, (1 + r) / p * (ca * (Real.log ξ - Real.log p) + C₁) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hrhs]
  apply Finset.sum_le_sum
  intro p hp
  simp only [hT, Finset.mem_filter, Nat.mem_primesLE] at hp
  obtain ⟨⟨hpξ, hpr⟩, hqp⟩ := hp
  have hqp' : (q:ℝ) ≤ p := by exact_mod_cast hqp
  have hp0 : (0:ℝ) < p := by linarith
  have hpξ' : (p:ℝ) ≤ ξ := (Nat.le_floor_iff' hpr.ne_zero).1 hpξ
  have hξp : 1 ≤ ξ / p := (one_le_div hp0).2 hpξ'
  have hH := (abs_le.1 (hC₁ (ξ / p) hξp)).2
  rw [Real.log_div (by linarith) hp0.ne'] at hH
  have hhf : hf p ≤ (1 + r) / p := by
    rw [glow_hf_prime hpr, div_le_div_iff₀ (by linarith) hp0]
    have h2 : 2 ≤ r * ((p:ℝ) - 2) := by
      rw [hr, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      linarith
    nlinarith
  have hHnn : 0 ≤ ca * (Real.log ξ - Real.log p) + C₁ := by
    have : Real.log p ≤ Real.log ξ := Real.log_le_log hp0 hpξ'
    nlinarith
  calc hf p * Hf a (ξ / p) ≤ hf p * (ca * (Real.log ξ - Real.log p) + C₁) :=
        mul_le_mul_of_nonneg_left (by linarith) (glow_hf_nonneg p)
    _ ≤ (1 + r) / p * (ca * (Real.log ξ - Real.log p) + C₁) :=
        mul_le_mul_of_nonneg_right hhf hHnn

private lemma glow_T_split (q n : ℕ) (hqn : q ≤ n) (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) :
    ∑ p ∈ n.primesLE, f p - ∑ p ∈ q.primesLE, f p ≤
        ∑ p ∈ (n.primesLE).filter (fun p => q ≤ p), f p ∧
      ∑ p ∈ (n.primesLE).filter (fun p => q ≤ p), f p ≤
        ∑ p ∈ n.primesLE, f p - ∑ p ∈ q.primesLE, f p + f q := by
  have hsplit := Finset.sum_filter_add_sum_filter_not n.primesLE (fun p => q ≤ p) f
  have h1 : (n.primesLE).filter (fun p => ¬ q ≤ p) ⊆ q.primesLE := by
    intro p hp
    simp only [Finset.mem_filter, Nat.mem_primesLE] at hp ⊢
    exact ⟨by omega, hp.1.2⟩
  have h2 : q.primesLE ⊆ (n.primesLE).filter (fun p => ¬ q ≤ p) ∪ {q} := by
    intro p hp
    simp only [Finset.mem_union, Finset.mem_filter, Nat.mem_primesLE,
      Finset.mem_singleton] at hp ⊢
    by_cases hpq : p = q
    · right; exact hpq
    · left; exact ⟨⟨by omega, hp.2⟩, by omega⟩
  have s1 := Finset.sum_le_sum_of_subset_of_nonneg h1 (fun p _ _ => hf p)
  have s2 := (Finset.sum_le_sum_of_subset_of_nonneg h2 (fun p _ _ => hf p)).trans
    (glow_sum_union_le hf)
  simp only [Finset.sum_singleton] at s2
  constructor <;> linarith

/-- The arithmetic core of part (ii). -/
private lemma glow_arith2 {ca C₁ K δ L u lu l2 qi r S1 S3 H G TS lξ : ℝ}
    (hca : 0 < ca) (hC0 : 0 ≤ C₁) (hK0 : 0 ≤ K) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hL : 0 < L)
    (hu1 : 1 ≤ u) (hu3 : u ≤ 3) (hlu1 : lu ≤ 1) (hl2 : 0 ≤ l2)
    (hqi0 : 0 ≤ qi) (hqi1 : qi ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hlξ : lξ = u * L)
    (hA : S1 ≤ lu + 2 * δ + qi) (hB : lξ - l2 - L - 2 * K ≤ S3)
    (hH : ca * lξ - C₁ ≤ H) (hHle : H ≤ G + TS)
    (hTs : TS ≤ (1 + r) * (ca * (lξ * S1 - S3) + C₁ * S1)) :
    ca * L * (2 * u - u * lu - 1)
      - (C₁ + r * ca * L + 2 * (3 * ca * L * (2 * δ + qi) + ca * (l2 + 2 * K) + 4 * C₁))
      ≤ G := by
  subst hlξ
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 3 * ca * L * (2 * δ + qi) + ca * (l2 + 2 * K) + 4 * C₁ :=
    ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have e1 : u * L * S1 ≤ u * L * (lu + 2 * δ + qi) :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  have e2 : C₁ * S1 ≤ C₁ * (lu + 2 * δ + qi) := mul_le_mul_of_nonneg_left hA hC0
  have e3 : u * L * (2 * δ + qi) ≤ 3 * L * (2 * δ + qi) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu3 hL.le) (by positivity)
  have e4 : C₁ * (lu + 2 * δ + qi) ≤ C₁ * 4 := mul_le_mul_of_nonneg_left (by linarith) hC0
  have e5 : ca * (u * L * S1 - S3) ≤
      ca * (u * L * (lu + 2 * δ + qi) - (u * L - l2 - L - 2 * K)) :=
    mul_le_mul_of_nonneg_left (by linarith) hca.le
  have e6 : ca * (u * L * (2 * δ + qi)) ≤ ca * (3 * L * (2 * δ + qi)) :=
    mul_le_mul_of_nonneg_left e3 hca.le
  have e7 : ca * (u * L * (lu + 2 * δ + qi) - (u * L - l2 - L - 2 * K)) =
      ca * L * (u * lu - u + 1) + ca * (u * L * (2 * δ + qi)) + ca * (l2 + 2 * K) := by ring
  have hX : ca * (u * L * S1 - S3) + C₁ * S1 ≤ ca * L * (u * lu - u + 1) + R := by
    rw [hR]; linarith
  have f1 := mul_le_mul_of_nonneg_left hX (by linarith : (0:ℝ) ≤ 1 + r)
  have f2 : r * (ca * L * (u * lu - u + 1)) ≤ r * (ca * L) := by
    apply mul_le_mul_of_nonneg_left _ hr0
    have h1 : 0 ≤ ca * L := by positivity
    have h2 : u * lu ≤ u * 1 := mul_le_mul_of_nonneg_left hlu1 (by linarith)
    have h3 : u * lu - u + 1 ≤ 1 := by linarith
    calc ca * L * (u * lu - u + 1) ≤ ca * L * 1 := mul_le_mul_of_nonneg_left h3 h1
      _ = ca * L := mul_one _
  have f3 : r * R ≤ R := mul_le_of_le_one_left hR0 hr1
  have f4 : (1 + r) * (ca * L * (u * lu - u + 1) + R) =
      ca * L * (u * lu - u + 1) + R + r * (ca * L * (u * lu - u + 1)) + r * R := by ring
  have f5 : ca * L * (2 * u - u * lu - 1) = ca * (u * L) - ca * L * (u * lu - u + 1) := by ring
  rw [← hR]
  linarith

private lemma glow_G_lower2 (a : ℤ) (ca C₁ K δ M : ℝ) (hca : 0 < ca) (hK0 : 0 ≤ K)
    (hC₁ : ∀ ξ, 1 ≤ ξ → |Hf a ξ - ca * Real.log ξ| ≤ C₁)
    (hK : ∀ n : ℕ, 1 ≤ n → |(∑ p ∈ n.primesLE, Real.log p / (p : ℝ)) - Real.log n| ≤ K)
    (q : ℕ) (hq : 4 ≤ q) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hM : ∀ z : ℝ, (q:ℝ) ≤ z →
      |(∑ p ∈ ⌊z⌋₊.primesLE, 1 / (p:ℝ)) - Real.log (Real.log z) - M| ≤ δ)
    (ξ : ℝ) (hqξ : (q:ℝ) ≤ ξ) (hue : Real.log ξ / Real.log q ≤ Real.exp 1) :
    ca * Real.log q * (2 * (Real.log ξ / Real.log q) -
        (Real.log ξ / Real.log q) * Real.log (Real.log ξ / Real.log q) - 1)
      - (C₁ + 2 / ((q:ℝ) - 2) * ca * Real.log q +
          2 * (3 * ca * Real.log q * (2 * δ + 1 / q) + ca * (Real.log 2 + 2 * K) + 4 * C₁))
      ≤ Gf a q ξ := by
  have hq' : (4:ℝ) ≤ q := by exact_mod_cast hq
  have hL : 0 < Real.log q := Real.log_pos (by linarith)
  have hξ0 : 0 < ξ := by linarith
  have hlξL : Real.log q ≤ Real.log ξ := Real.log_le_log (by linarith) hqξ
  have hlξ : 0 < Real.log ξ := lt_of_lt_of_le hL hlξL
  have hC0 : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 1 le_rfl)
  have hlogξ : Real.log ξ = Real.log ξ / Real.log q * Real.log q :=
    (div_mul_cancel₀ _ hL.ne').symm
  have hu1 : 1 ≤ Real.log ξ / Real.log q := (le_div_iff₀ hL).2 (by linarith)
  have hu3 : Real.log ξ / Real.log q ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hlu1 : Real.log (Real.log ξ / Real.log q) ≤ 1 := by
    calc Real.log (Real.log ξ / Real.log q) ≤ Real.log (Real.exp 1) :=
          Real.log_le_log (by linarith) hue
      _ = 1 := Real.log_exp 1
  have hqfl : q ≤ ⌊ξ⌋₊ := Nat.le_floor hqξ
  have hA : ∑ p ∈ (⌊ξ⌋₊.primesLE).filter (fun p => q ≤ p), 1 / (p:ℝ) ≤
      Real.log (Real.log ξ / Real.log q) + 2 * δ + 1 / q := by
    have hsp := (glow_T_split q ⌊ξ⌋₊ hqfl (fun p => 1 / (p:ℝ)) (fun p => by positivity)).2
    have hMξ := (abs_le.1 (hM ξ hqξ)).2
    have hMq := (abs_le.1 (hM q le_rfl)).1
    rw [Nat.floor_natCast] at hMq
    have hlu : Real.log (Real.log ξ / Real.log q) = Real.log (Real.log ξ) - Real.log (Real.log q) :=
      Real.log_div hlξ.ne' hL.ne'
    linarith
  have hB : Real.log ξ - Real.log 2 - Real.log q - 2 * K ≤
      ∑ p ∈ (⌊ξ⌋₊.primesLE).filter (fun p => q ≤ p), Real.log p / (p:ℝ) := by
    have hsp := (glow_T_split q ⌊ξ⌋₊ hqfl (fun p => Real.log p / (p:ℝ))
      (fun p => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p))).1
    have hfl1 : 1 ≤ ⌊ξ⌋₊ := by omega
    have hKξ := (abs_le.1 (hK ⌊ξ⌋₊ hfl1)).1
    have hKq := (abs_le.1 (hK q (by omega))).2
    have hfl : Real.log ξ ≤ Real.log 2 + Real.log ⌊ξ⌋₊ := by
      have h1 : ξ < ⌊ξ⌋₊ + 1 := Nat.lt_floor_add_one ξ
      have h2 : (1:ℝ) ≤ ⌊ξ⌋₊ := by exact_mod_cast hfl1
      rw [← Real.log_mul (by norm_num) (by linarith)]
      exact Real.log_le_log hξ0 (by linarith)
    linarith
  have hHξ : ca * Real.log ξ - C₁ ≤ Hf a ξ := by
    have := (abs_le.1 (hC₁ ξ (by linarith))).1
    linarith
  have hr0 : 0 ≤ 2 / ((q:ℝ) - 2) := div_nonneg (by norm_num) (by linarith)
  have hr1 : 2 / ((q:ℝ) - 2) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hq1 : 1 / (q:ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hq0 : 0 ≤ 1 / (q:ℝ) := by positivity
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  exact glow_arith2 hca hC0 hK0 hδ0 hδ1 hL hu1 hu3 hlu1 hl2 hq0 hq1 hr0 hr1 hlogξ hA hB hHξ
    (glow_H_le a q ξ) (glow_T_sum_le a ca C₁ hca hC₁ q (by omega) ξ)

/-- Turning a lower bound for `G` into one for `V * G`. -/
private lemma glow_combine {V G L ca κ f E δ' η F₀ : ℝ} (hV : 0 ≤ V) (hG : ca * L * f - E ≤ G)
    (hca : 0 < ca) (hVL : |V * L - κ| ≤ δ') (hf0 : 0 ≤ f) (hfF : f ≤ F₀)
    (hE : E ≤ L * η) (hη : 0 ≤ η) :
    ca * κ * f - F₀ * ca * δ' - (κ + δ') * η ≤ V * G := by
  have hδ : 0 ≤ δ' := (abs_nonneg _).trans hVL
  obtain ⟨h1, h2⟩ := abs_le.1 hVL
  have e1 : V * (ca * L * f - E) ≤ V * G := mul_le_mul_of_nonneg_left hG hV
  have e2 : (κ - δ') * (ca * f) ≤ (V * L) * (ca * f) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have e3 : V * E ≤ V * (L * η) := mul_le_mul_of_nonneg_left hE hV
  have e4 : (V * L) * η ≤ (κ + δ') * η := mul_le_mul_of_nonneg_right (by linarith) hη
  have e5 : δ' * (ca * f) ≤ δ' * (ca * F₀) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfF hca.le) hδ
  linarith

private lemma glow_part1 (a : ℤ) (ha : Even a) (ca C₁ κ δ' : ℝ) (hca : 0 < ca)
    (hC₁ : ∀ ξ, 1 ≤ ξ → |Hf a ξ - ca * Real.log ξ| ≤ C₁)
    (q : ℕ) (hq : 2 ≤ q) (hVq : |Vf a q * Real.log q - κ| ≤ δ') (ξ : ℝ) (hξ1 : 1 < ξ)
    (hξq : ξ ≤ q) :
    ca * κ * (Real.log ξ / Real.log q) - 1 * ca * δ' - (κ + δ') * (C₁ / Real.log q) ≤
      Vf a q * Gf a q ξ := by
  have hL : 0 < Real.log q := Real.log_pos (Nat.one_lt_cast.2 (by omega))
  have hC0 : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 1 le_rfl)
  rw [Gf_eq_Hf a q ξ hξq]
  have hlξ : 0 < Real.log ξ := Real.log_pos hξ1
  have hlξq : Real.log ξ ≤ Real.log q := Real.log_le_log (by linarith) hξq
  have hH := (abs_le.1 (hC₁ ξ hξ1.le)).1
  have e : ca * Real.log q * (Real.log ξ / Real.log q) = ca * Real.log ξ := by field_simp
  refine glow_combine (glow_V_nonneg a ha q) (E := C₁) ?_ hca hVq
    (div_nonneg hlξ.le hL.le) ((div_le_one hL).2 hlξq) ?_ (div_nonneg hC0 hL.le)
  · linarith
  · rw [mul_div_cancel₀ _ hL.ne']

private lemma glow_part2 (a : ℤ) (ha : Even a) (ca C₁ K δ M κ δ' : ℝ) (hca : 0 < ca) (hK0 : 0 ≤ K)
    (hC₁ : ∀ ξ, 1 ≤ ξ → |Hf a ξ - ca * Real.log ξ| ≤ C₁)
    (hK : ∀ n : ℕ, 1 ≤ n → |(∑ p ∈ n.primesLE, Real.log p / (p : ℝ)) - Real.log n| ≤ K)
    (q : ℕ) (hq : 4 ≤ q) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hM : ∀ z : ℝ, (q:ℝ) ≤ z →
      |(∑ p ∈ ⌊z⌋₊.primesLE, 1 / (p:ℝ)) - Real.log (Real.log z) - M| ≤ δ)
    (hVq : |Vf a q * Real.log q - κ| ≤ δ')
    (ξ : ℝ) (hqξ : (q:ℝ) ≤ ξ) (hξe : ξ ≤ (q:ℝ) ^ Real.exp 1) :
    ca * κ * (2 * (Real.log ξ / Real.log q) -
        (Real.log ξ / Real.log q) * Real.log (Real.log ξ / Real.log q) - 1)
      - 5 * ca * δ'
      - (κ + δ') * (C₁ / Real.log q + 2 / ((q:ℝ) - 2) * ca +
          2 * (3 * ca * (2 * δ + 1 / q) + (ca * (Real.log 2 + 2 * K) + 4 * C₁) / Real.log q))
      ≤ Vf a q * Gf a q ξ := by
  have hq' : (4:ℝ) ≤ q := by exact_mod_cast hq
  have hL : 0 < Real.log q := Real.log_pos (by linarith)
  have hC0 : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 1 le_rfl)
  have hlξe : Real.log ξ ≤ Real.exp 1 * Real.log q := by
    calc Real.log ξ ≤ Real.log ((q:ℝ) ^ Real.exp 1) :=
          Real.log_le_log (by linarith) hξe
      _ = Real.exp 1 * Real.log q := Real.log_rpow (by linarith) _
  have hue : Real.log ξ / Real.log q ≤ Real.exp 1 := (div_le_iff₀ hL).2 hlξe
  have hlξL : Real.log q ≤ Real.log ξ := Real.log_le_log (by linarith) hqξ
  have hu1 : 1 ≤ Real.log ξ / Real.log q := (le_div_iff₀ hL).2 (by linarith)
  have hu3 : Real.log ξ / Real.log q ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hlu0 : 0 ≤ Real.log (Real.log ξ / Real.log q) := Real.log_nonneg hu1
  have hlu1 : Real.log (Real.log ξ / Real.log q) ≤ 1 := by
    calc Real.log (Real.log ξ / Real.log q) ≤ Real.log (Real.exp 1) :=
          Real.log_le_log (by linarith) hue
      _ = 1 := Real.log_exp 1
  have hG := glow_G_lower2 a ca C₁ K δ M hca hK0 hC₁ hK q hq hδ0 hδ1 hM ξ hqξ hue
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hq0 : 0 ≤ 1 / (q:ℝ) := by positivity
  have hr0 : 0 ≤ 2 / ((q:ℝ) - 2) := div_nonneg (by norm_num) (by linarith)
  refine glow_combine (glow_V_nonneg a ha q) hG hca hVq ?_ ?_ (le_of_eq ?_) ?_
  · nlinarith [mul_le_mul_of_nonneg_left hlu1 (by linarith : (0:ℝ) ≤ Real.log ξ / Real.log q)]
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ Real.log ξ / Real.log q) hlu0]
  · field_simp
    ring
  · positivity

/-! ### Assembly -/

private lemma glow_ev_div_log (X s : ℝ) (hs : 0 < s) : ∀ᶠ x : ℝ in atTop, X / Real.log x ≤ s := by
  have h : Tendsto (fun x : ℝ => X / Real.log x) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  exact (h.eventually (gt_mem_nhds hs)).mono (fun x hx => hx.le)

private lemma glow_ev_div_sub (X s c : ℝ) (hs : 0 < s) : ∀ᶠ x : ℝ in atTop, X / (x - c) ≤ s := by
  have h1 : Tendsto (fun x : ℝ => x - c) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-c) tendsto_id
  have h : Tendsto (fun x : ℝ => X / (x - c)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop h1
  exact (h.eventually (gt_mem_nhds hs)).mono (fun x hx => hx.le)

private theorem G_lower (a : ℤ) (ha : Even a) (ha0 : a ≠ 0) :
    ∀ ε : ℝ, 0 < ε → ∃ q₀ : ℝ, ∀ q : ℕ, q₀ ≤ q → ∀ ξ : ℝ, 1 < ξ →
      (ξ ≤ q → Real.exp (-Real.eulerMascheroniConstant) * (Real.log ξ / Real.log q) - ε
          ≤ Vf a q * Gf a q ξ) ∧
      ((q : ℝ) ≤ ξ → ξ ≤ (q : ℝ) ^ Real.exp 1 →
        Real.exp (-Real.eulerMascheroniConstant) *
            (2 * (Real.log ξ / Real.log q) -
              (Real.log ξ / Real.log q) * Real.log (Real.log ξ / Real.log q) - 1) - ε
          ≤ Vf a q * Gf a q ξ) ∧
      (∀ c : ℝ, 0 < c → c ≤ 3 →
        1 - Real.exp (Real.exp c - 1 + ε - c * (Real.log ξ / Real.log q)) ≤ Vf a q * Gf a q ξ)
    := by
  intro ε hε
  obtain ⟨hca, -⟩ := ca_spec a ha ha0
  obtain ⟨C₁, hC₁⟩ := H_asymp a ha ha0
  have hC0 : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 1 le_rfl)
  have hV := V_asymp a ha ha0
  obtain ⟨K₀, hK₀⟩ := glow_mertens1
  have hK : ∀ n : ℕ, 1 ≤ n →
      |(∑ p ∈ n.primesLE, Real.log p / (p : ℝ)) - Real.log n| ≤ max K₀ 0 :=
    fun n hn => (hK₀ n hn).trans (le_max_left _ _)
  have hK0 : 0 ≤ max K₀ 0 := le_max_right _ _
  obtain ⟨K₃, hK₃0, hK₃⟩ := glow_K3 a
  obtain ⟨M, hM2⟩ : ∃ M : ℝ, Tendsto (fun x : ℝ ↦
      (∑ p ∈ ⌊x⌋₊.primesLE, 1 / (p : ℝ)) - Real.log (Real.log x)) atTop (nhds M) :=
    ⟨_, MetaMathlibExt.tendsto_sum_primesLE_floor_one_div_sub_log_log⟩
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = Real.exp (-Real.eulerMascheroniConstant) / ca a := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκdef]; positivity
  have hcaκ : ca a * κ = Real.exp (-Real.eulerMascheroniConstant) := by
    rw [hκdef]; field_simp
  obtain ⟨δ', hδ'0, hδ'1, hδ'2⟩ : ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ 1 ∧ 10 * ca a * δ' ≤ ε := by
    refine ⟨min 1 (ε / (10 * ca a)), by positivity, min_le_left _ _, ?_⟩
    have : min 1 (ε / (10 * ca a)) ≤ ε / (10 * ca a) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨t, ht0, ht1⟩ : ∃ t : ℝ, 0 < t ∧ 2 * (κ + 1) * t ≤ ε :=
    ⟨ε / (2 * (κ + 1)), by positivity, by rw [mul_div_cancel₀ _ (by positivity)]⟩
  obtain ⟨δ, hδ0, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 48 * ca a * δ ≤ t := by
    refine ⟨min 1 (t / (48 * ca a)), by positivity, min_le_left _ _, ?_⟩
    have : min 1 (t / (48 * ca a)) ≤ t / (48 * ca a) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hVev : ∀ᶠ x : ℝ in atTop, |Vf a x * Real.log x - κ| ≤ δ' := by
    rw [hκdef]
    exact ((Metric.tendsto_nhds.1 hV) δ' hδ'0).mono
      (fun x hx => by rw [Real.dist_eq] at hx; exact hx.le)
  have hMev : ∀ᶠ x : ℝ in atTop, ∀ z : ℝ, x ≤ z →
      |(∑ p ∈ ⌊z⌋₊.primesLE, 1 / (p:ℝ)) - Real.log (Real.log z) - M| ≤ δ := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((Metric.tendsto_nhds.1 hM2) δ hδ0)
    exact Filter.eventually_atTop.2 ⟨N, fun x hx z hz => by
      have := hN z (hx.trans hz); rw [Real.dist_eq] at this; exact this.le⟩
  have hev := (eventually_ge_atTop (8:ℝ)).and (hVev.and (hMev.and
    ((glow_ev_div_log ((Real.exp 3 - 1) * K₃) ε hε).and
    ((glow_ev_div_log C₁ (t / 8) (by positivity)).and
    ((glow_ev_div_sub (2 * ca a) (t / 8) 2 (by positivity)).and
    ((glow_ev_div_sub (6 * ca a) (t / 8) 0 (by positivity)).and
    (glow_ev_div_log (2 * (ca a * (Real.log 2 + 2 * max K₀ 0) + 4 * C₁)) (t / 4)
      (by positivity))))))))
  obtain ⟨q₀, hq₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨q₀, fun q hq ξ hξ => ?_⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hq₀ q hq
  have hq8 : 8 ≤ q := by exact_mod_cast c1
  have hL : 0 < Real.log q := Real.log_pos (by linarith)
  rw [sub_zero] at c7
  have hC1L : 0 ≤ C₁ / Real.log q := div_nonneg hC0 hL.le
  refine ⟨fun hξq => ?_, fun hqξ hξe => ?_, fun c hc0 hc3 => ?_⟩
  · have h := glow_part1 a ha (ca a) C₁ κ δ' hca hC₁ q (by omega) c2 ξ hξ hξq
    rw [hcaκ] at h
    have e1 : (κ + δ') * (C₁ / Real.log q) ≤ (κ + 1) * (t / 8) :=
      mul_le_mul (by linarith) c5 hC1L (by linarith)
    nlinarith
  · have h := glow_part2 a ha (ca a) C₁ (max K₀ 0) δ M κ δ' hca hK0 hC₁ hK q (by omega)
      hδ0.le hδ1 c3 c2 ξ hqξ hξe
    rw [hcaκ] at h
    set η := C₁ / Real.log q + 2 / ((q:ℝ) - 2) * ca a +
          2 * (3 * ca a * (2 * δ + 1 / q) +
            (ca a * (Real.log 2 + 2 * max K₀ 0) + 4 * C₁) / Real.log q) with hη
    have hηt : η ≤ t := by
      have e1 : 2 / ((q:ℝ) - 2) * ca a = 2 * ca a / ((q:ℝ) - 2) := by ring
      have e2 : 2 * (3 * ca a * (2 * δ + 1 / q) +
            (ca a * (Real.log 2 + 2 * max K₀ 0) + 4 * C₁) / Real.log q) =
          12 * ca a * δ + 6 * ca a / q +
            2 * (ca a * (Real.log 2 + 2 * max K₀ 0) + 4 * C₁) / Real.log q := by ring
      rw [hη, e1, e2]
      linarith
    have hη0 : 0 ≤ η := by
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have : (0:ℝ) ≤ (q:ℝ) - 2 := by linarith
      rw [hη]; positivity
    have e1 : (κ + δ') * η ≤ (κ + 1) * t := mul_le_mul (by linarith) hηt hη0 (by linarith)
    nlinarith
  · have hε' : (Real.exp 3 - 1) * K₃ ≤ ε * Real.log q := by
      rw [div_le_iff₀ hL] at c4; exact c4
    exact glow_part3 a ha K₃ hK₃0 hK₃ q (by omega) ε hε' ξ (by linarith) c hc0 hc3

end SelbergDenominator

section BlockEstimate

open Real Finset Filter


private theorem star_three_le {a : ℤ} (ha : Even a) {p : ℕ} (hp : p.Prime) (hpa : ¬ (p : ℤ) ∣ a) :
    3 ≤ p := by
  have h2 := hp.two_le
  rcases h2.lt_or_eq with h | h
  · omega
  · subst h
    exact absurd (even_iff_two_dvd.mp ha) (by exact_mod_cast hpa)

private theorem star_mem_sp {a : ℤ} {y : ℝ} {p : ℕ} (hp : p ∈ sievePrimes a y) :
    p.Prime ∧ ¬ (p : ℤ) ∣ a ∧ (p : ℝ) < y := by
  simp only [sievePrimes, mem_filter] at hp
  exact hp.2

private theorem star_mem_sdiff {a : ℤ} {y w : ℝ} {p : ℕ}
    (hp : p ∈ sievePrimes a y \ sievePrimes a w) :
    p.Prime ∧ ¬ (p : ℤ) ∣ a ∧ (p : ℝ) < y ∧ w ≤ p := by
  rw [Finset.mem_sdiff] at hp
  obtain ⟨h1, h2, h3⟩ := star_mem_sp hp.1
  refine ⟨h1, h2, h3, ?_⟩
  by_contra hlt
  push Not at hlt
  apply hp.2
  simp only [sievePrimes, mem_filter, mem_range]
  exact ⟨Nat.lt_ceil.mpr hlt, h1, h2, hlt⟩

private theorem star_sp_mono (a : ℤ) {y y' : ℝ} (h : y ≤ y') : sievePrimes a y ⊆ sievePrimes a y'
    := by
  intro p hp
  simp only [sievePrimes, mem_filter, mem_range] at hp ⊢
  exact ⟨lt_of_lt_of_le hp.1 (Nat.ceil_mono h), hp.2.1, hp.2.2.1, lt_of_lt_of_le hp.2.2.2 h⟩

private theorem star_Vf_pos {a : ℤ} (ha : Even a) (y : ℝ) : 0 < Vf a y := by
  unfold Vf
  apply prod_pos
  intro p hp
  obtain ⟨h1, h2, -⟩ := star_mem_sp hp
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast star_three_le ha h1 h2
  have h4 : 1 / ((p : ℝ) - 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  linarith

private theorem star_split (a : ℤ) (f : ℕ → ℝ) {w y z : ℝ} (hwy : w ≤ y) (hyz : y ≤ z) :
    ∑ q ∈ sievePrimes a z \ sievePrimes a w, f q =
      ∑ q ∈ sievePrimes a y \ sievePrimes a w, f q +
        ∑ q ∈ sievePrimes a z \ sievePrimes a y, f q := by
  rw [sum_sdiff_eq_sub (star_sp_mono a (hwy.trans hyz)), sum_sdiff_eq_sub (star_sp_mono a hwy),
    sum_sdiff_eq_sub (star_sp_mono a hyz)]
  ring

private theorem star_split_range (a : ℤ) (f : ℕ → ℝ) (t : ℕ → ℝ) (n : ℕ)
    (ht : ∀ i < n, t i ≤ t (i + 1)) :
    t 0 ≤ t n ∧ ∑ q ∈ sievePrimes a (t n) \ sievePrimes a (t 0), f q =
      ∑ i ∈ range n, ∑ q ∈ sievePrimes a (t (i + 1)) \ sievePrimes a (t i), f q := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h0, hs⟩ := ih (fun i hi => ht i (by omega))
    have hn := ht n (by omega)
    refine ⟨h0.trans hn, ?_⟩
    rw [star_split a f h0 hn, hs, sum_range_succ]

private theorem star_alg {V G ℓ d : ℝ} (hV : 0 < V) (hd : 0 < d) (hℓ : 0 < ℓ) (h : ℓ ≤ V * G) :
    (1 / d) * (1 / G - V) ≤ (1 / ℓ - 1) * (V / d) := by
  have hG : 0 < G := by
    by_contra hG; push Not at hG; nlinarith
  have h1 : 1 / G ≤ V / ℓ := by
    rw [div_le_div_iff₀ hG hℓ]; linarith
  calc (1 / d) * (1 / G - V) ≤ (1 / d) * (V / ℓ - V) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (1 / ℓ - 1) * (V / d) := by field_simp

private theorem star_alg2 {V G E d : ℝ} (hV : 0 < V) (hd : 0 < d) (hE0 : 0 ≤ E) (hE : E ≤ 1 / 2)
    (h : 1 - E ≤ V * G) :
    (1 / d) * (1 / G - V) ≤ (2 * E) * (V / d) := by
  have hVG : 1 / 2 ≤ V * G := by linarith
  have hG : 0 < G := by
    by_contra hG; push Not at hG; nlinarith
  have h1 : 1 / G - V ≤ 2 * E * V := by
    have : 1 / G - V = V * (1 - V * G) / (V * G) := by field_simp
    rw [this, div_le_iff₀ (by positivity)]
    have h2 : 1 - V * G ≤ 2 * E * (V * G) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 hV.le]
  calc (1 / d) * (1 / G - V) ≤ (1 / d) * (2 * E * V) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (2 * E) * (V / d) := by field_simp

private theorem star_block_sum {a : ℤ} (ha : Even a) (f : ℕ → ℝ) {y y' ℓ : ℝ} (hyy' : y ≤ y')
    (hℓ : 0 < ℓ) (h : ∀ q ∈ sievePrimes a y' \ sievePrimes a y, ℓ ≤ Vf a q * Gf a q (f q)) :
    ∑ q ∈ sievePrimes a y' \ sievePrimes a y, (1 / ((q : ℝ) - 1)) * (1 / Gf a q (f q) - Vf a q)
      ≤ (1 / ℓ - 1) * (Vf a y - Vf a y') := by
  rw [V_telescope a y y' hyy', mul_sum]
  apply sum_le_sum
  intro q hq
  obtain ⟨h1, -, -, -⟩ := star_mem_sdiff hq
  have : (2 : ℝ) ≤ q := by exact_mod_cast h1.two_le
  exact star_alg (star_Vf_pos ha q) (by linarith) hℓ (h q hq)


private theorem star_harmonic : (harmonic 64 : ℝ) < 4.743891 := by
  have h : harmonic 64 < 4743891 / 1000000 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have h' : ((harmonic 64 : ℚ) : ℝ) < ((4743891 / 1000000 : ℚ) : ℝ) := by exact_mod_cast h
  norm_num at h' ⊢

private theorem star_gamma_lt : eulerMascheroniConstant < 0.58501 := by
  have h := eulerMascheroniConstant_lt_eulerMascheroniSeq' 64
  have h1 : eulerMascheroniSeq' 64 = (harmonic 64 : ℝ) - Real.log 64 := by
    simp [eulerMascheroniSeq']
  have h3 : Real.log 64 = 6 * Real.log 2 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; norm_num
  have h4 := Real.log_two_gt_d9
  have h2 := star_harmonic
  linarith

private theorem star_g : (0.557 : ℝ) ≤ exp (-eulerMascheroniConstant) := by
  have h1 := star_gamma_lt
  have h2 : exp (0.58501 : ℝ) ≤ 1.7953 := by
    refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 8) (by norm_num)).trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h3 : exp (-(0.58501 : ℝ)) ≤ exp (-eulerMascheroniConstant) :=
    exp_le_exp.mpr (by linarith)
  rw [exp_neg] at h3
  have h4 : (0.557 : ℝ) ≤ (exp 0.58501)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (exp_pos _)]
    linarith
  linarith

private theorem star_exp_two : exp (2 : ℝ) ≤ 7.3891 := by
  have h : exp (2 : ℝ) = exp 1 ^ 2 := by rw [exp_one_pow]; norm_num
  rw [h]
  have := Real.exp_one_lt_d9
  have h0 := (exp_pos 1).le
  nlinarith

private theorem star_exp_three_halves : exp (1.5 : ℝ) ≤ 4.4818 := by
  have h : exp (1.5 : ℝ) ^ 2 = exp 1 ^ 3 := by
    rw [exp_one_pow, ← exp_nat_mul]; norm_num
  have h1 := Real.exp_one_lt_d9
  have h0 := (exp_pos 1).le
  have h3 : exp 1 ^ 3 ≤ 20.0856 := by
    have : exp 1 ^ 3 ≤ 2.7182818286 ^ 3 := pow_le_pow_left₀ h0 h1.le 3
    linarith [show (2.7182818286 : ℝ) ^ 3 ≤ 20.0856 by norm_num]
  have h5 := exp_pos (1.5 : ℝ)
  nlinarith

/-- The conclusion of `SiftedShiftedPrimes.G_lower` for fixed `ε` and threshold `q₀`. -/
private def star_GL (a : ℤ) (ε q₀ : ℝ) : Prop :=
  ∀ q : ℕ, q₀ ≤ q → ∀ ξ : ℝ, 1 < ξ →
      (ξ ≤ q → Real.exp (-Real.eulerMascheroniConstant) * (Real.log ξ / Real.log q) - ε
          ≤ Vf a q * Gf a q ξ) ∧
      ((q : ℝ) ≤ ξ → ξ ≤ (q : ℝ) ^ Real.exp 1 →
        Real.exp (-Real.eulerMascheroniConstant) *
            (2 * (Real.log ξ / Real.log q) -
              (Real.log ξ / Real.log q) * Real.log (Real.log ξ / Real.log q) - 1) - ε
          ≤ Vf a q * Gf a q ξ) ∧
      (∀ c : ℝ, 0 < c → c ≤ 3 →
        1 - Real.exp (Real.exp c - 1 + ε - c * (Real.log ξ / Real.log q)) ≤ Vf a q * Gf a q ξ)

private theorem star_mono_step {a : ℤ} (ha : Even a) (q : ℕ) {ξ' ξ : ℝ} (h : ξ' ≤ ξ) :
    Vf a q * Gf a q ξ' ≤ Vf a q * Gf a q ξ :=
  mul_le_mul_of_nonneg_left (Gf_mono a q h) (star_Vf_pos ha q).le

private theorem star_logratio {q : ℕ} (hq : 2 ≤ q) (u : ℝ) :
    Real.log ((q : ℝ) ^ u) / Real.log q = u := by
  have h1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have : 0 < Real.log q := Real.log_pos h1
  rw [Real.log_rpow (by linarith), mul_div_assoc, div_self this.ne', mul_one]

private theorem star_case_lin {a : ℤ} (ha : Even a) {ε q₀ : ℝ} (hGL : star_GL a ε q₀) {ub ℓ : ℝ}
    (hub0 : 0 < ub) (hub1 : ub ≤ 1) (hℓ : ℓ ≤ 0.557 * ub - ε) :
    ∀ q : ℕ, q₀ ≤ q → 3 ≤ q → ∀ ξ : ℝ, (q : ℝ) ^ ub ≤ ξ → ℓ ≤ Vf a q * Gf a q ξ := by
  intro q hq0 hq3 ξ hξ
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have h1 : 1 < (q : ℝ) ^ ub := Real.one_lt_rpow hq1 hub0
  have h2 : (q : ℝ) ^ ub ≤ q := by
    calc (q : ℝ) ^ ub ≤ (q : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq1.le hub1
      _ = q := Real.rpow_one _
  have h3 := (hGL q hq0 _ h1).1 h2
  rw [star_logratio (by omega) ub] at h3
  have h4 : 0.557 * ub ≤ exp (-eulerMascheroniConstant) * ub :=
    mul_le_mul_of_nonneg_right star_g hub0.le
  linarith [star_mono_step ha q hξ]

private theorem star_case_one {a : ℤ} (ha : Even a) {ε q₀ : ℝ} (hGL : star_GL a ε q₀) {ub lam ℓ : ℝ}
    (hub1 : 1 ≤ ub) (hub2 : ub ≤ 2.718) (hlam0 : 0 ≤ lam)
    (hlam : ub ≤ ∑ i ∈ range 10, lam ^ i / (i.factorial : ℝ))
    (hX : 0 ≤ 2 * ub - ub * lam - 1) (hℓ : ℓ ≤ 0.557 * (2 * ub - ub * lam - 1) - ε) :
    ∀ q : ℕ, q₀ ≤ q → 3 ≤ q → ∀ ξ : ℝ, (q : ℝ) ^ ub ≤ ξ → ℓ ≤ Vf a q * Gf a q ξ := by
  intro q hq0 hq3 ξ hξ
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hub0 : 0 < ub := by linarith
  have h1 : 1 < (q : ℝ) ^ ub := Real.one_lt_rpow hq1 hub0
  have hlog : Real.log ub ≤ lam := by
    rw [Real.log_le_iff_le_exp hub0]
    exact hlam.trans (Real.sum_le_exp_of_nonneg hlam0 10)
  have h2 : (q : ℝ) ≤ (q : ℝ) ^ ub := by
    calc (q : ℝ) = (q : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (q : ℝ) ^ ub := Real.rpow_le_rpow_of_exponent_le hq1.le hub1
  have h3 : (q : ℝ) ^ ub ≤ (q : ℝ) ^ (exp 1) :=
    Real.rpow_le_rpow_of_exponent_le hq1.le (by linarith [Real.exp_one_gt_d9])
  have h4 := (hGL q hq0 _ h1).2.1 h2 h3
  rw [star_logratio (by omega) ub] at h4
  have hX' : 2 * ub - ub * lam - 1 ≤ 2 * ub - ub * Real.log ub - 1 := by nlinarith
  have h5 : 0.557 * (2 * ub - ub * lam - 1) ≤
      exp (-eulerMascheroniConstant) * (2 * ub - ub * Real.log ub - 1) :=
    mul_le_mul star_g hX' hX (exp_pos _).le
  linarith [star_mono_step ha q hξ]

private theorem star_case_rankin {a : ℤ} (ha : Even a) {ε q₀ : ℝ} (hGL : star_GL a ε q₀)
    {c ec ub ℓ : ℝ} (k : ℕ) (hc0 : 0 < c) (hc3 : c ≤ 3) (hec : exp c ≤ ec) (hub0 : 0 < ub)
    (hm : ec - 1 + ε - c * ub ≤ -k) (hℓ : ℓ ≤ 1 - 1 / 2.7182818283 ^ k) :
    ∀ q : ℕ, q₀ ≤ q → 3 ≤ q → ∀ ξ : ℝ, (q : ℝ) ^ ub ≤ ξ → ℓ ≤ Vf a q * Gf a q ξ := by
  intro q hq0 hq3 ξ hξ
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have h1 : 1 < (q : ℝ) ^ ub := Real.one_lt_rpow hq1 hub0
  have h4 := (hGL q hq0 _ h1).2.2 c hc0 hc3
  rw [star_logratio (by omega) ub] at h4
  have he : exp (exp c - 1 + ε - c * ub) ≤ 1 / 2.7182818283 ^ k := by
    calc exp (exp c - 1 + ε - c * ub) ≤ exp (-(k : ℝ)) := exp_le_exp.mpr (by linarith)
      _ = 1 / exp 1 ^ k := by rw [exp_neg, exp_one_pow, one_div]
      _ ≤ 1 / 2.7182818283 ^ k :=
        one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le k)
  linarith [star_mono_step ha q hξ]


private theorem star_logxi {x B : ℝ} (hx : 1 < x) {q : ℕ} (hq : 1 ≤ q) :
    Real.log (√((√x / Real.log x ^ B) / q)) =
      (Real.log x / 2 - B * Real.log (Real.log x) - Real.log q) / 2 := by
  have hL : 0 < Real.log x := Real.log_pos hx
  have hs : 0 < √x := Real.sqrt_pos.mpr (by linarith)
  have hLB : 0 < Real.log x ^ B := Real.rpow_pos_of_pos hL _
  have hD : 0 < √x / Real.log x ^ B := div_pos hs hLB
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [Real.log_sqrt (div_pos hD hq').le, Real.log_div hD.ne' hq'.ne',
    Real.log_div hs.ne' hLB.ne', Real.log_sqrt (by linarith), Real.log_rpow hL]

private theorem star_xi_pos {x B : ℝ} (hx : 1 < x) {q : ℕ} (hq : 1 ≤ q) :
    0 < √((√x / Real.log x ^ B) / q) := by
  have hL : 0 < Real.log x := Real.log_pos hx
  have hs : 0 < √x := Real.sqrt_pos.mpr (by linarith)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  exact Real.sqrt_pos.mpr (div_pos (div_pos hs (Real.rpow_pos_of_pos hL _)) hq')

private theorem star_logxi_ge {x B : ℝ} (hx : 1 < x)
    (hBL : B * Real.log (Real.log x) ≤ 0.0002 * Real.log x) {q : ℕ} (hq : 1 ≤ q) :
    (2.499 * (Real.log x / 5) - Real.log q) / 2 ≤ Real.log (√((√x / Real.log x ^ B) / q)) := by
  rw [star_logxi hx hq]
  linarith

private theorem star_log_lt {x s : ℝ} (hx : 0 < x) {q : ℕ} (hq : 1 ≤ q)
    (h : (q : ℝ) < (x ^ ((1 : ℝ) / 5)) ^ s) : Real.log q < s * (Real.log x / 5) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have := Real.log_lt_log hq' h
  rw [Real.log_rpow (Real.rpow_pos_of_pos hx _), Real.log_rpow hx] at this
  linarith

/-- In a block below `z ^ τ'`, the point `ξ_q` lies above `q ^ ub`. -/
private theorem star_xi_ge_rpow {x B : ℝ} (hx : 1 < x)
    (hBL : B * Real.log (Real.log x) ≤ 0.0002 * Real.log x) {q : ℕ} (hq : 1 ≤ q)
    {τ' ub : ℝ} (hub0 : 0 < ub) (hτ : (1 + 2 * ub) * τ' ≤ 2.499)
    (hlq : Real.log q < τ' * (Real.log x / 5)) :
    (q : ℝ) ^ ub ≤ √((√x / Real.log x ^ B) / q) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hL : 0 < Real.log x := Real.log_pos hx
  have h1 := star_logxi_ge hx hBL hq
  have h2 : (1 + 2 * ub) * Real.log q ≤ 2.499 * (Real.log x / 5) := by
    calc (1 + 2 * ub) * Real.log q ≤ (1 + 2 * ub) * (τ' * (Real.log x / 5)) :=
          mul_le_mul_of_nonneg_left hlq.le (by linarith)
      _ = ((1 + 2 * ub) * τ') * (Real.log x / 5) := by ring
      _ ≤ 2.499 * (Real.log x / 5) := mul_le_mul_of_nonneg_right hτ (by linarith)
  rw [Real.rpow_def_of_pos hq', ← Real.exp_log (star_xi_pos hx hq (B := B))]
  exact exp_le_exp.mpr (by linarith)

/-- Region I, a single prime: the Rankin bound with `c = 1`. -/
private theorem star_regionI_q {a : ℤ} (ha : Even a) {ε q₀ : ℝ} (hGL : star_GL a ε q₀)
    (hε : ε ≤ 1 / 1000) {q : ℕ} (hq0 : q₀ ≤ q) (hq3 : 3 ≤ q) {lz ξ : ℝ} (hlz : 0 < lz)
    (hξ0 : 0 < ξ) (hlq : Real.log q ≤ 0.1 * lz)
    (hlξ : (2.499 * lz - Real.log q) / 2 ≤ Real.log ξ) :
    (1 / ((q : ℝ) - 1)) * (1 / Gf a q ξ - Vf a q) ≤
      (0.1 * (Real.log q / lz) ^ 2) * (Vf a q / ((q : ℝ) - 1)) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hlq0 : 0 < Real.log q := Real.log_pos hq1
  set lq := Real.log q with hlq_def
  set r := lq / lz with hr
  have hr0 : 0 < r := div_pos hlq0 hlz
  have hr1 : r ≤ 0.1 := by rw [hr, div_le_iff₀ hlz]; linarith
  set u := Real.log ξ / lq with hu
  have hulq : u * lq = Real.log ξ := by rw [hu]; field_simp
  have hu1 : 11.995 ≤ u := by
    have : 11.995 * lq ≤ u * lq := by rw [hulq]; linarith
    exact le_of_mul_le_mul_right this hlq0
  have hu2 : 1.1995 ≤ u * r := by
    have : u * r = (u * lq) / lz := by rw [hr]; ring
    rw [this, le_div_iff₀ hlz, hulq]; linarith
  have hlξpos : 0 < Real.log ξ := by nlinarith
  have hξ1 : 1 < ξ := (Real.log_pos_iff hξ0.le).mp hlξpos
  have h3 := (hGL q hq0 ξ hξ1).2.2 1 one_pos (by norm_num)
  rw [← hu, one_mul] at h3
  set E := exp (exp 1 - 1 + ε - u) with hE
  have hE0 : 0 ≤ E := (exp_pos _).le
  -- `E ≤ e² / e^u ≤ 7.3891 * 10! / u ^ 10`
  have hexpu : u ^ 10 / 3628800 ≤ exp u := by
    have := Real.pow_div_factorial_le_exp u (by linarith) 10
    simpa [Nat.factorial] using this
  have hE1 : E ≤ exp 2 / exp u := by
    rw [hE, ← exp_sub]
    exact exp_le_exp.mpr (by linarith [Real.exp_one_lt_d9])
  have hu10 : 0 < u ^ 10 := by positivity
  have hE2 : E ≤ 7.3891 * 3628800 / u ^ 10 := by
    calc E ≤ exp 2 / exp u := hE1
      _ ≤ 7.3891 / (u ^ 10 / 3628800) :=
          div_le_div₀ (by norm_num) star_exp_two (by positivity) hexpu
      _ = 7.3891 * 3628800 / u ^ 10 := by field_simp
  have hu8 : 11.995 ^ 8 ≤ u ^ 8 := pow_le_pow_left₀ (by norm_num) hu1 8
  have hur : 1.1995 ^ 2 ≤ (u * r) ^ 2 := pow_le_pow_left₀ (by norm_num) hu2 2
  have hE3 : E ≤ 0.05 * r ^ 2 := by
    have key : 7.3891 * 3628800 ≤ 0.05 * r ^ 2 * u ^ 10 := by
      have : u ^ 10 * r ^ 2 = u ^ 8 * (u * r) ^ 2 := by ring
      have h5 : 11.995 ^ 8 * 1.1995 ^ 2 ≤ u ^ 10 * r ^ 2 := by
        rw [this]; exact mul_le_mul hu8 hur (by norm_num) (by positivity)
      nlinarith
    calc E ≤ 7.3891 * 3628800 / u ^ 10 := hE2
      _ ≤ 0.05 * r ^ 2 := by rw [div_le_iff₀ hu10]; linarith
  have hEhalf : E ≤ 1 / 2 := by nlinarith
  have := star_alg2 (star_Vf_pos ha q) (by linarith : (0 : ℝ) < q - 1) hE0 hEhalf h3
  calc (1 / ((q : ℝ) - 1)) * (1 / Gf a q ξ - Vf a q) ≤ (2 * E) * (Vf a q / ((q : ℝ) - 1)) :=
        this
    _ ≤ (0.1 * r ^ 2) * (Vf a q / ((q : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_right (by linarith)
          (div_nonneg (star_Vf_pos ha q).le (by linarith))

/-- Mertens' first theorem, crude form, over the sieving primes (`2` is excluded). -/
private theorem star_mertens {a : ℤ} (ha : Even a) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      ∑ q ∈ sievePrimes a Y, Real.log q / ((q : ℝ) - 1) ≤ 1.6 * Real.log Y := by
  obtain ⟨C, hC⟩ := Chebyshev.exists_abs_sum_residueClass_div_sub_log_le (q := 1) 1 isUnit_one
  simp only [Nat.totient_one, Nat.cast_one, div_one, ArithmeticFunction.vonMangoldt.residueClass,
    Set.indicator_apply, Set.mem_ofPred_eq, Subsingleton.elim (_ : ZMod 1) 1, ite_true] at hC
  refine ⟨max 1 (exp (15 * |C|)), fun Y hY => ?_⟩
  have hY1 : 1 ≤ Y := le_trans (le_max_left _ _) hY
  have hlogY : 15 * |C| ≤ Real.log Y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact le_trans (le_max_right _ _) hY
  have h1 := (abs_le.mp (hC Y hY1)).2
  have hsub : sievePrimes a Y ⊆ Ioc 0 ⌊Y⌋₊ := by
    intro p hp
    obtain ⟨hp1, -, hp3⟩ := star_mem_sp hp
    simp only [mem_Ioc]
    exact ⟨hp1.pos, Nat.le_floor hp3.le⟩
  have h2 : ∑ q ∈ sievePrimes a Y, Real.log q / ((q : ℝ) - 1) ≤
      ∑ q ∈ sievePrimes a Y, 1.5 * (ArithmeticFunction.vonMangoldt q / (q : ℝ)) := by
    apply sum_le_sum
    intro p hp
    obtain ⟨hp1, hp2, -⟩ := star_mem_sp hp
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast star_three_le ha hp1 hp2
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp1]
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    rw [div_le_iff₀ (by linarith), mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith
  have h4 : ∑ q ∈ sievePrimes a Y, ArithmeticFunction.vonMangoldt q / (q : ℝ) ≤
      ∑ n ∈ Ioc 0 ⌊Y⌋₊, ArithmeticFunction.vonMangoldt n / (n : ℝ) :=
    sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ =>
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n))
  rw [← mul_sum] at h2
  have := le_abs_self C
  linarith


/-- Region I: primes from `w` to `y₀ = z ^ 0.1`. -/
private theorem star_regionI_sum {a : ℤ} (ha : Even a) {ε q₀ : ℝ} (hGL : star_GL a ε q₀)
    (hε : ε ≤ 1 / 1000) {κ w y₀ lz : ℝ} (f : ℕ → ℝ) (hκ : 0 ≤ κ) (hlz : 0 < lz)
    (hy₀ : Real.log y₀ ≤ 0.1 * lz) (hw : q₀ ≤ w)
    (hV : ∀ q : ℕ, w ≤ q → Vf a q * Real.log q ≤ 1.1 * κ)
    (hM : ∑ q ∈ sievePrimes a y₀, Real.log q / ((q : ℝ) - 1) ≤ 1.6 * Real.log y₀)
    (hf : ∀ q : ℕ, 1 ≤ q → 0 < f q ∧ (2.499 * lz - Real.log q) / 2 ≤ Real.log (f q)) :
    ∑ q ∈ sievePrimes a y₀ \ sievePrimes a w, (1 / ((q : ℝ) - 1)) * (1 / Gf a q (f q) - Vf a q)
      ≤ 0.02 * κ / lz := by
  have hnn : ∀ q ∈ sievePrimes a y₀, 0 ≤ (0.11 * κ / lz ^ 2) * (Real.log q / ((q : ℝ) - 1)) := by
    intro q hq
    obtain ⟨hp, -, -⟩ := star_mem_sp hq
    have : (2 : ℝ) ≤ q := by exact_mod_cast hp.two_le
    have : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
    have : 0 ≤ Real.log q / ((q : ℝ) - 1) := div_nonneg this (by linarith)
    positivity
  calc ∑ q ∈ sievePrimes a y₀ \ sievePrimes a w,
        (1 / ((q : ℝ) - 1)) * (1 / Gf a q (f q) - Vf a q)
      ≤ ∑ q ∈ sievePrimes a y₀ \ sievePrimes a w,
          (0.11 * κ / lz ^ 2) * (Real.log q / ((q : ℝ) - 1)) := by
        apply sum_le_sum
        intro q hq
        obtain ⟨hp, hpa, hqy, hwq⟩ := star_mem_sdiff hq
        have hq3 := star_three_le ha hp hpa
        have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
        have hlq0 : 0 < Real.log q := Real.log_pos hq1
        have hlq : Real.log q ≤ 0.1 * lz :=
          (Real.log_lt_log (by linarith) hqy).le.trans hy₀
        obtain ⟨hf1, hf2⟩ := hf q (by omega)
        refine (star_regionI_q ha hGL hε (hw.trans hwq) hq3 hlz hf1 hlq hf2).trans ?_
        have hVq := hV q hwq
        have e1 : (0.1 * (Real.log q / lz) ^ 2) * (Vf a q / ((q : ℝ) - 1)) =
            (0.1 / lz ^ 2) * (Vf a q * Real.log q) * (Real.log q / ((q : ℝ) - 1)) := by
          field_simp
        have e2 : (0.11 * κ / lz ^ 2) * (Real.log q / ((q : ℝ) - 1)) =
            (0.1 / lz ^ 2) * (1.1 * κ) * (Real.log q / ((q : ℝ) - 1)) := by
          field_simp; ring
        rw [e1, e2]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVq (by positivity))
          (div_nonneg hlq0.le (by linarith))
    _ ≤ ∑ q ∈ sievePrimes a y₀, (0.11 * κ / lz ^ 2) * (Real.log q / ((q : ℝ) - 1)) :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset (fun q hq _ => hnn q hq)
    _ = (0.11 * κ / lz ^ 2) * ∑ q ∈ sievePrimes a y₀, Real.log q / ((q : ℝ) - 1) := by
        rw [mul_sum]
    _ ≤ (0.11 * κ / lz ^ 2) * (1.6 * (0.1 * lz)) := by
        apply mul_le_mul_of_nonneg_left (hM.trans (by linarith)) (by positivity)
    _ ≤ 0.02 * κ / lz := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hlz]
        nlinarith [mul_nonneg hκ (pow_pos hlz 3).le]

/-! ### The block table -/

/-- Block endpoints (as exponents of `z`). -/
private def star_tau : ℕ → ℝ
  | 0 => 0.1
  | 1 => 0.17
  | 2 => 0.22
  | 3 => 0.4
  | 4 => 0.495
  | 5 => 0.585
  | 6 => 0.685
  | 7 => 0.79
  | 8 => 0.895
  | _ => 1

/-- Lower bounds for `u_q = log ξ_q / log q` in each block. -/
private def star_ub : ℕ → ℝ
  | 0 => 6.85
  | 1 => 5.179
  | 2 => 2.623
  | 3 => 2.024
  | 4 => 1.635
  | 5 => 1.324
  | 6 => 1.081
  | 7 => 0.896
  | _ => 0.7495

/-- Lower bounds for `V G` in each block. -/
private def star_ell : ℕ → ℝ
  | 0 => 0.999
  | 1 => 0.981
  | 2 => 0.954
  | 3 => 0.9
  | 4 => 0.815
  | 5 => 0.709
  | 6 => 0.599
  | 7 => 0.498
  | _ => 0.416

/-- What each block needs. -/
private def star_blockOK (a : ℤ) (q₀ τ τ' ub ℓ : ℝ) : Prop :=
  0.1 ≤ τ ∧ τ ≤ τ' ∧ 0 < ub ∧ (1 + 2 * ub) * τ' ≤ 2.499 ∧ 0 < ℓ ∧
    ∀ q : ℕ, q₀ ≤ q → 3 ≤ q → ∀ ξ : ℝ, (q : ℝ) ^ ub ≤ ξ → ℓ ≤ Vf a q * Gf a q ξ

private theorem star_table_ok {a : ℤ} (ha : Even a) {q₀ : ℝ} (hGL : star_GL a (1 / 1000) q₀) :
    ∀ i < 9, star_blockOK a q₀ (star_tau i) (star_tau (i + 1)) (star_ub i) (star_ell i) := by
  intro i hi
  interval_cases i <;> simp only [star_blockOK, star_tau, star_ub, star_ell] <;>
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  · exact star_case_rankin ha hGL 7 (by norm_num) (by norm_num) star_exp_two (by norm_num)
      (by norm_num) (by norm_num)
  · exact star_case_rankin ha hGL 4 (by norm_num) (by norm_num) star_exp_three_halves
      (by norm_num) (by norm_num) (by norm_num)
  · exact star_case_one ha hGL (lam := 0.965) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  · exact star_case_one ha hGL (lam := 0.706) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  · exact star_case_one ha hGL (lam := 0.492) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  · exact star_case_one ha hGL (lam := 0.281) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  · exact star_case_one ha hGL (lam := 0.078) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  · exact star_case_lin ha hGL (by norm_num) (by norm_num) (by norm_num)
  · exact star_case_lin ha hGL (by norm_num) (by norm_num) (by norm_num)

private theorem star_table_sum :
    ∑ i ∈ range 9, (1 / star_ell i - 1) * (1 / star_tau i - 1 / star_tau (i + 1)) ≤ 0.8 := by
  simp only [sum_range_succ, sum_range_zero, star_tau, star_ell]
  norm_num


private theorem star_Vlim {a : ℤ} (ha : Even a) (ha0 : a ≠ 0) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun x : ℝ => Vf a ((x ^ ((1 : ℝ) / 5)) ^ s) * Real.log (x ^ ((1 : ℝ) / 5)))
      atTop (nhds (exp (-eulerMascheroniConstant) / ca a / s)) := by
  have hz : Tendsto (fun x : ℝ => (x ^ ((1 : ℝ) / 5)) ^ s) atTop atTop :=
    (tendsto_rpow_atTop hs).comp (tendsto_rpow_atTop (by norm_num))
  have h := ((V_asymp a ha ha0).comp hz).div_const s
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp]
  rw [Real.log_rpow (Real.rpow_pos_of_pos hx _)]
  field_simp

/-- The weighted block sum, times `log z`. -/
private def star_F (a : ℤ) (z : ℝ) : ℝ :=
  ∑ i ∈ range 9, (1 / star_ell i - 1) *
    ((Vf a (z ^ star_tau i) - Vf a (z ^ star_tau (i + 1))) * Real.log z)

private theorem star_tau_zero : star_tau 0 = 0.1 := rfl

private theorem star_tau_nine : star_tau 9 = 1 := rfl

/-- The deterministic part: for a fixed good `x`. -/
private theorem star_det {a : ℤ} (ha : Even a) {q₀ : ℝ} (hGL : star_GL a (1 / 1000) q₀)
    {κ w B x z : ℝ} (hκ : 0 ≤ κ) (hw : q₀ ≤ w)
    (hV : ∀ q : ℕ, w ≤ q → Vf a q * Real.log q ≤ 1.1 * κ)
    (hM : ∑ q ∈ sievePrimes a (z ^ star_tau 0), Real.log q / ((q : ℝ) - 1)
      ≤ 1.6 * Real.log (z ^ star_tau 0))
    (hx : 1 < x) (hBL : B * Real.log (Real.log x) ≤ 0.0002 * Real.log x)
    (hz1 : 1 ≤ z) (hlz : Real.log z = Real.log x / 5)
    (hwz : w ≤ z ^ star_tau 0) :
    ∑ q ∈ sievePrimes a z \ sievePrimes a w,
        (1 / ((q : ℝ) - 1)) * (1 / Gf a q (√((√x / Real.log x ^ B) / q)) - Vf a q)
      ≤ (0.02 * κ + star_F a z) / Real.log z := by
  have hL : 0 < Real.log x := Real.log_pos hx
  have hlzpos : 0 < Real.log z := by rw [hlz]; positivity
  have hz0 : 0 < z := by linarith
  have hOK := star_table_ok ha hGL
  have hmono : ∀ i < 9, z ^ star_tau i ≤ z ^ star_tau (i + 1) :=
    fun i hi => Real.rpow_le_rpow_of_exponent_le hz1 (hOK i hi).2.1
  have h0i : ∀ i < 9, z ^ star_tau 0 ≤ z ^ star_tau i := fun i hi =>
    Real.rpow_le_rpow_of_exponent_le hz1 (by rw [star_tau_zero]; exact (hOK i hi).1)
  have ht9 : z ^ star_tau 9 = z := by rw [star_tau_nine, Real.rpow_one]
  obtain ⟨h09, hrange⟩ := star_split_range a
    (fun q : ℕ => (1 / ((q : ℝ) - 1)) * (1 / Gf a q (√((√x / Real.log x ^ B) / q)) - Vf a q))
    (fun i => z ^ star_tau i) 9 hmono
  rw [ht9] at h09 hrange
  have hsplit := star_split a
    (fun q : ℕ => (1 / ((q : ℝ) - 1)) * (1 / Gf a q (√((√x / Real.log x ^ B) / q)) - Vf a q))
    hwz h09
  beta_reduce at hsplit
  -- region I
  have hI := star_regionI_sum ha hGL (le_refl _) (y₀ := z ^ star_tau 0) (lz := Real.log z)
    (fun q : ℕ => √((√x / Real.log x ^ B) / q)) hκ hlzpos
    (by rw [Real.log_rpow hz0, star_tau_zero]) hw hV hM
    (fun q hq => ⟨star_xi_pos hx hq, by rw [hlz]; exact star_logxi_ge hx hBL hq⟩)
  -- blocks
  have hB : ∀ i ∈ range 9,
      ∑ q ∈ sievePrimes a (z ^ star_tau (i + 1)) \ sievePrimes a (z ^ star_tau i),
        (1 / ((q : ℝ) - 1)) * (1 / Gf a q (√((√x / Real.log x ^ B) / q)) - Vf a q)
      ≤ (1 / star_ell i - 1) * (Vf a (z ^ star_tau i) - Vf a (z ^ star_tau (i + 1))) := by
    intro i hi
    rw [mem_range] at hi
    obtain ⟨-, -, hub0, hτ, hℓ0, hcase⟩ := hOK i hi
    refine star_block_sum ha (fun q : ℕ => √((√x / Real.log x ^ B) / q)) (hmono i hi) hℓ0 ?_
    intro q hq
    obtain ⟨hp, hpa, hqy, hwq⟩ := star_mem_sdiff hq
    have hq3 := star_three_le ha hp hpa
    have hq0 : q₀ ≤ q := hw.trans (hwz.trans ((h0i i hi).trans hwq))
    have hlq : Real.log q < star_tau (i + 1) * (Real.log x / 5) := by
      have := Real.log_lt_log (by exact_mod_cast (by omega : 0 < q)) hqy
      rwa [Real.log_rpow hz0, hlz] at this
    exact hcase q hq0 hq3 _ (star_xi_ge_rpow hx hBL (by omega) hub0 hτ hlq)
  rw [hsplit, hrange]
  calc _ ≤ 0.02 * κ / Real.log z + ∑ i ∈ range 9,
        (1 / star_ell i - 1) * (Vf a (z ^ star_tau i) - Vf a (z ^ star_tau (i + 1))) :=
        add_le_add hI (sum_le_sum hB)
    _ = (0.02 * κ + star_F a z) / Real.log z := by
        rw [add_div, star_F, sum_div]
        congr 1
        apply sum_congr rfl
        intro i _
        field_simp


private theorem star_F_tendsto {a : ℤ} (ha : Even a) (ha0 : a ≠ 0) :
    Tendsto (fun x : ℝ => star_F a (x ^ ((1 : ℝ) / 5))) atTop
      (nhds (∑ i ∈ range 9, (1 / star_ell i - 1) *
        (exp (-eulerMascheroniConstant) / ca a / star_tau i -
          exp (-eulerMascheroniConstant) / ca a / star_tau (i + 1)))) := by
  unfold star_F
  apply tendsto_finsetSum
  intro i hi
  rw [mem_range] at hi
  have hpos : ∀ j ≤ 9, 0 < star_tau j := by
    intro j hj
    interval_cases j <;> norm_num [star_tau]
  apply Tendsto.const_mul
  simp only [sub_mul]
  exact (star_Vlim ha ha0 (hpos i (by omega))).sub (star_Vlim ha ha0 (hpos (i + 1) (by omega)))

private theorem star (a : ℤ) (ha : Even a) (ha0 : a ≠ 0) (B : ℝ) (hB : 0 < B) :
    ∃ w : ℝ, 2 ≤ w ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℝ in atTop,
      ∑ q ∈ sievePrimes a (x ^ ((1 : ℝ) / 5)) \ sievePrimes a w,
          (1 / ((q : ℝ) - 1)) * (1 / Gf a q (√((√x / Real.log x ^ B) / q)) - Vf a q)
        ≤ (1 - δ) * Vf a (x ^ ((1 : ℝ) / 5)) := by
  have hca := ca_spec a ha ha0
  set κ := exp (-eulerMascheroniConstant) / ca a with hκdef
  have hκ : 0 < κ := div_pos (exp_pos _) hca.1
  obtain ⟨q₀, hq₀⟩ := G_lower a ha ha0 (1 / 1000) (by norm_num)
  have hGL : star_GL a (1 / 1000) q₀ := hq₀
  obtain ⟨Y₁, hY₁⟩ : ∃ Y₁ : ℝ, ∀ y ≥ Y₁, Vf a y * Real.log y ≤ 1.1 * κ :=
    eventually_atTop.mp ((V_asymp a ha ha0).eventually_le_const (by linarith))
  obtain ⟨Y₂, hY₂⟩ := star_mertens ha
  refine ⟨max (max q₀ Y₁) 3, le_trans (by norm_num) (le_max_right _ _), 1 / 10, by norm_num, ?_⟩
  set w := max (max q₀ Y₁) 3 with hw
  have hwq₀ : q₀ ≤ w := le_trans (le_max_left _ _) (le_max_left _ _)
  have hwY₁ : Y₁ ≤ w := le_trans (le_max_right _ _) (le_max_left _ _)
  -- eventual facts
  have e2 : ∀ᶠ x : ℝ in atTop, B * Real.log (Real.log x) ≤ 0.0002 * Real.log x := by
    have hc : (0 : ℝ) < 0.0002 / B := by positivity
    have h1 := Real.tendsto_log_atTop.eventually (Real.isLittleO_log_id_atTop.bound hc)
    filter_upwards [h1, eventually_gt_atTop 1] with x hx hx1
    have hL : 0 < Real.log x := Real.log_pos hx1
    simp only [id, Real.norm_eq_abs, abs_of_pos hL] at hx
    have := le_abs_self (Real.log (Real.log x))
    have h3 : B * Real.log (Real.log x) ≤ B * (0.0002 / B * Real.log x) :=
      mul_le_mul_of_nonneg_left (this.trans hx) hB.le
    rw [← mul_assoc, mul_div_cancel₀ _ hB.ne'] at h3
    exact h3
  have e3 : ∀ᶠ x : ℝ in atTop, max w Y₂ ≤ (x ^ ((1 : ℝ) / 5)) ^ star_tau 0 :=
    ((tendsto_rpow_atTop (by norm_num [star_tau] : (0 : ℝ) < star_tau 0)).comp
      (tendsto_rpow_atTop (by norm_num))).eventually_ge_atTop _
  have hsum : ∑ i ∈ range 9, (1 / star_ell i - 1) *
      (κ / star_tau i - κ / star_tau (i + 1)) ≤ 0.8 * κ := by
    have : ∑ i ∈ range 9, (1 / star_ell i - 1) * (κ / star_tau i - κ / star_tau (i + 1)) =
        (∑ i ∈ range 9, (1 / star_ell i - 1) * (1 / star_tau i - 1 / star_tau (i + 1))) * κ := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      ring
    rw [this]
    exact mul_le_mul_of_nonneg_right star_table_sum hκ.le
  have e4 : ∀ᶠ x : ℝ in atTop, star_F a (x ^ ((1 : ℝ) / 5)) < 0.85 * κ :=
    (star_F_tendsto ha ha0).eventually_lt_const (by linarith)
  have e5 : ∀ᶠ x : ℝ in atTop,
      0.87 * κ < 0.9 * (Vf a (x ^ ((1 : ℝ) / 5)) * Real.log (x ^ ((1 : ℝ) / 5))) := by
    have h := (star_Vlim ha ha0 (s := 1) one_pos).const_mul 0.9
    simp only [Real.rpow_one, div_one] at h
    exact h.eventually_const_lt (by linarith)
  filter_upwards [eventually_gt_atTop 1, e2, e3, e4, e5] with x hx h2 h3 h4 h5
  have hx0 : 0 < x := by linarith
  have hz1 : 1 ≤ x ^ ((1 : ℝ) / 5) := Real.one_le_rpow hx.le (by norm_num)
  have hlz : Real.log (x ^ ((1 : ℝ) / 5)) = Real.log x / 5 := by
    rw [Real.log_rpow hx0]; ring
  have hL : 0 < Real.log x := Real.log_pos hx
  have hlzpos : 0 < Real.log (x ^ ((1 : ℝ) / 5)) := by rw [hlz]; positivity
  have hdet := star_det ha hGL hκ.le hwq₀ (fun q hq => hY₁ q (hwY₁.trans hq))
    (hY₂ _ ((le_max_right _ _).trans h3)) hx h2 hz1 hlz ((le_max_left _ _).trans h3) (B := B)
  refine hdet.trans ?_
  rw [div_le_iff₀ hlzpos]
  linarith

end BlockEstimate

section Conclusion

open Real Finset Filter


private theorem fin_Pz_pos (a : ℤ) (y : ℝ) : 0 < Pz a y := by
  unfold Pz
  exact Finset.prod_pos fun p hp => (Finset.mem_filter.1 hp).2.1.pos

private theorem fin_Pz_coprime (a : ℤ) (y : ℝ) : Nat.Coprime (Pz a y) a.natAbs := by
  unfold Pz
  refine Nat.Coprime.prod_left fun p hp => ?_
  obtain ⟨-, hp, hpa, -⟩ := Finset.mem_filter.1 hp
  refine (Nat.Prime.coprime_iff_not_dvd hp).2 fun h => hpa ?_
  exact Int.natCast_dvd.2 h

private theorem fin_Pz_squarefree (a : ℤ) (y : ℝ) : Squarefree (Pz a y) := by
  unfold Pz
  refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ ?_
  · intro p hp q hq hpq
    have hp' := (Finset.mem_filter.1 hp).2.1
    have hq' := (Finset.mem_filter.1 hq).2.1
    exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes hp' hq').2 hpq)
  · intro p hp
    exact (Finset.mem_filter.1 hp).2.1.squarefree

/-- Pairs of small divisors of `Pz a y` grouped by their least common multiple. -/
private theorem fin_pair_aggregate (a : ℤ) (y ξ : ℝ) (f : ℕ → ℝ) (hf : ∀ m, 0 ≤ f m) :
    ∑ d₁ ∈ (Pz a y).divisors.filter (fun d : ℕ => (d : ℝ) < ξ),
      ∑ d₂ ∈ (Pz a y).divisors.filter (fun d : ℕ => (d : ℝ) < ξ), f (Nat.lcm d₁ d₂)
    ≤ ∑ m ∈ (Icc 1 ⌊ξ ^ 2⌋₊).filter (fun m : ℕ => Nat.Coprime m a.natAbs),
        (3 : ℝ) ^ (ArithmeticFunction.cardDistinctFactors m) * f m := by
  set S := (Pz a y).divisors.filter (fun d : ℕ => (d : ℝ) < ξ) with hS
  set T := (Icc 1 ⌊ξ ^ 2⌋₊).filter (fun m : ℕ => Nat.Coprime m a.natAbs) with hT
  have hP0 : Pz a y ≠ 0 := (fin_Pz_pos a y).ne'
  rw [← Finset.sum_product']
  have hmaps : ∀ p ∈ S ×ˢ S, Nat.lcm p.1 p.2 ∈ T := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    obtain ⟨h1d, h1ξ⟩ := Finset.mem_filter.1 h1
    obtain ⟨h2d, h2ξ⟩ := Finset.mem_filter.1 h2
    have hd1 : p.1 ∣ Pz a y := Nat.dvd_of_mem_divisors h1d
    have hd2 : p.2 ∣ Pz a y := Nat.dvd_of_mem_divisors h2d
    have hp1 : 0 < p.1 := Nat.pos_of_dvd_of_pos hd1 (fin_Pz_pos a y)
    have hp2 : 0 < p.2 := Nat.pos_of_dvd_of_pos hd2 (fin_Pz_pos a y)
    have hl : Nat.lcm p.1 p.2 ∣ Pz a y := Nat.lcm_dvd hd1 hd2
    have hlpos : 0 < Nat.lcm p.1 p.2 := Nat.lcm_pos hp1 hp2
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hlpos, ?_⟩,
      Nat.Coprime.coprime_dvd_left hl (fin_Pz_coprime a y)⟩
    have hle : (Nat.lcm p.1 p.2 : ℝ) ≤ (p.1 : ℝ) * p.2 := by
      exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hp1 hp2) (Nat.lcm_dvd_mul p.1 p.2)
    have h1' : (1 : ℝ) ≤ p.1 := by exact_mod_cast hp1
    have hlt : (p.1 : ℝ) * p.2 < ξ ^ 2 := by
      rw [sq]
      exact mul_lt_mul'' h1ξ h2ξ (by positivity) (by positivity)
    exact Nat.le_floor (hle.trans hlt.le)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun m hm => ?_
  have hfib : ∑ p ∈ (S ×ˢ S).filter (fun p => Nat.lcm p.1 p.2 = m), f (Nat.lcm p.1 p.2)
      = ((S ×ˢ S).filter (fun p => Nat.lcm p.1 p.2 = m)).card * f m := by
    rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2], Finset.sum_const,
      nsmul_eq_mul]
  rw [hfib]
  refine mul_le_mul_of_nonneg_right ?_ (hf m)
  by_cases hsq : Squarefree m
  · have h3 : (((3 ^ ArithmeticFunction.cardDistinctFactors m : ℕ)) : ℝ)
        = (3 : ℝ) ^ (ArithmeticFunction.cardDistinctFactors m) := by push_cast; rfl
    rw [← h3, ← Nat.card_pair_lcm_eq hsq]
    refine Nat.cast_le.2 (Finset.card_le_card fun p hp => ?_)
    obtain ⟨hpS, hpm⟩ := Finset.mem_filter.1 hp
    have hm0 : m ≠ 0 := by
      have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hm).1).1
      omega
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, ?_⟩, hpm⟩
    · exact Nat.mem_divisors.2 ⟨hpm ▸ Nat.dvd_lcm_left _ _, hm0⟩
    · exact Nat.mem_divisors.2 ⟨hpm ▸ Nat.dvd_lcm_right _ _, hm0⟩
  · have : (S ×ˢ S).filter (fun p => Nat.lcm p.1 p.2 = m) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun p hp hpm => hsq ?_
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
      have hd1 : p.1 ∣ Pz a y := Nat.dvd_of_mem_divisors (Finset.mem_filter.1 h1).1
      have hd2 : p.2 ∣ Pz a y := Nat.dvd_of_mem_divisors (Finset.mem_filter.1 h2).1
      rw [← hpm]
      exact (fin_Pz_squarefree a y).squarefree_of_dvd (Nat.lcm_dvd hd1 hd2)
    rw [this, Finset.card_empty, Nat.cast_zero]
    positivity

private theorem fin_mem_Q {a : ℤ} {w z : ℝ} {q : ℕ} (h : q ∈ sievePrimes a z \ sievePrimes a w) :
    q.Prime ∧ ¬ (q : ℤ) ∣ a ∧ (q : ℝ) < z ∧ w ≤ q := by
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 h
  obtain ⟨-, hq, hqa, hqz⟩ := Finset.mem_filter.1 h1
  refine ⟨hq, hqa, hqz, ?_⟩
  rcases lt_or_ge (q : ℝ) w with hlt | hge
  · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_ceil.2 hlt), hq, hqa, hlt⟩) h2
  · exact hge

private theorem fin_coprime_Pz {a : ℤ} {q : ℕ} (hq : q.Prime) : Nat.Coprime q (Pz a q) := by
  unfold Pz
  refine Nat.Coprime.prod_right fun p hp => ?_
  obtain ⟨-, hp, -, hpq⟩ := Finset.mem_filter.1 hp
  have hne : q ≠ p := by
    intro h
    rw [h] at hpq
    exact lt_irrefl _ hpq
  exact (Nat.coprime_primes hq hp).2 hne

/-- The algebra of the lower bound. -/
private theorem fin_lower_algebra (x Tz Tw1 Vw Vz E Cf Cw L3 δ : ℝ) (Q : Finset ℕ) (Tq G V : ℕ → ℝ)
    (hx : 0 ≤ x)
    (hbuch : Tz = Tw1 - ∑ q ∈ Q, Tq q)
    (hsel : ∑ q ∈ Q, Tq q ≤ x / 2 * ∑ q ∈ Q, (1 / ((q : ℝ) - 1)) * (1 / G q) + E)
    (hE : E ≤ Cw * x / L3)
    (hfix : x * Vw / 2 - Cf * x / L3 ≤ Tw1)
    (htel : Vw - Vz = ∑ q ∈ Q, V q / ((q : ℝ) - 1))
    (hstar : ∑ q ∈ Q, (1 / ((q : ℝ) - 1)) * (1 / G q - V q) ≤ (1 - δ) * Vz) :
    x / 2 * (δ * Vz) - (Cf + Cw) * x / L3 ≤ Tz := by
  have hsplit : ∑ q ∈ Q, (1 / ((q : ℝ) - 1)) * (1 / G q) =
      ∑ q ∈ Q, (1 / ((q : ℝ) - 1)) * (1 / G q - V q) + ∑ q ∈ Q, V q / ((q : ℝ) - 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  have h1 : ∑ q ∈ Q, (1 / ((q : ℝ) - 1)) * (1 / G q) ≤ (1 - δ) * Vz + (Vw - Vz) := by
    rw [hsplit, htel]
    linarith
  have h2 : x / 2 * ∑ q ∈ Q, (1 / ((q : ℝ) - 1)) * (1 / G q) ≤
      x / 2 * ((1 - δ) * Vz + (Vw - Vz)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : (Cf + Cw) * x / L3 = Cf * x / L3 + Cw * x / L3 := by ring
  rw [h3]
  nlinarith

/-- Eventually `x^(1/5) ≤ √x / (log x)^B`. -/
private theorem fin_fifth_le_level (B : ℝ) :
    ∀ᶠ x : ℝ in atTop, x ^ ((1 : ℝ) / 5) ≤ √x / Real.log x ^ B := by
  have ho := (isLittleO_log_rpow_rpow_atTop B (show (0 : ℝ) < 3 / 10 by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [ho, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos hx1
  have hlB : 0 < Real.log x ^ B := Real.rpow_pos_of_pos hl B
  rw [Real.norm_of_nonneg hlB.le, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] at hx
  rw [le_div_iff₀ hlB, Real.sqrt_eq_rpow]
  calc x ^ ((1 : ℝ) / 5) * Real.log x ^ B ≤ x ^ ((1 : ℝ) / 5) * x ^ ((3 : ℝ) / 10) :=
        mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg hx0.le _)
    _ = x ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add hx0]; norm_num

private theorem fin_lower (a : ℤ) (ha : Even a) (ha0 : a ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, c * x / Real.log x ≤ Tw a x 1 (x ^ ((1 : ℝ) / 5)) := by
  obtain ⟨B, Cw, hB, hW⟩ := weighted_bv a 3 (by norm_num)
  obtain ⟨w, hw2, δ, hδ, hstar⟩ := star a ha ha0 B hB
  obtain ⟨Cf, hfix⟩ := fixed_w a w 3
  obtain ⟨hca, -⟩ := ca_spec a ha ha0
  set κ := Real.exp (-Real.eulerMascheroniConstant) / ca a with hκdef
  have hκ : 0 < κ := div_pos (Real.exp_pos _) hca
  have hz : Tendsto (fun x : ℝ => x ^ ((1 : ℝ) / 5)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hVz : ∀ᶠ x : ℝ in atTop,
      κ / 2 < Vf a (x ^ ((1 : ℝ) / 5)) * Real.log (x ^ ((1 : ℝ) / 5)) :=
    hz.eventually ((V_asymp a ha ha0).eventually (lt_mem_nhds (half_lt_self hκ)))
  set K : ℝ := 8 * (|Cf| + |Cw|) / (5 * δ * κ) + 1
  refine ⟨5 * δ * κ / 8, by positivity, ?_⟩
  filter_upwards [hW, hstar, hfix, hVz, hz.eventually (eventually_ge_atTop w),
    fin_fifth_le_level B, eventually_gt_atTop (1 : ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (Real.sqrt K))]
    with x hWx hstarx hfixx hVzx hwz hlev hx1 hlogK
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos hx1
  set z := x ^ ((1 : ℝ) / 5) with hzdef
  set Dl := √x / Real.log x ^ B with hDl
  set Q := sievePrimes a z \ sievePrimes a w with hQ
  have hz0 : 0 < z := Real.rpow_pos_of_pos hx0 _
  -- Selberg for every q
  have hsel : ∀ q ∈ Q, Tw a x q q ≤ x / 2 * ((1 / ((q : ℝ) - 1)) * (1 / Gf a q (√(Dl / q)))) +
      ∑ d₁ ∈ (Pz a q).divisors.filter (fun d : ℕ => (d : ℝ) < √(Dl / q)),
        ∑ d₂ ∈ (Pz a q).divisors.filter (fun d : ℕ => (d : ℝ) < √(Dl / q)),
          |rem a x (q * Nat.lcm d₁ d₂)| := by
    intro q hq
    obtain ⟨hqp, -, hqz, -⟩ := fin_mem_Q hq
    have hq1 : (1 : ℝ) < q := by exact_mod_cast hqp.one_lt
    have hξ : 1 < √(Dl / q) := by
      rw [Real.lt_sqrt zero_le_one, one_pow, one_lt_div (by linarith)]
      linarith
    have h := selberg_upper a ha x hx0 q (q : ℝ)
      (√(Dl / q)) hξ (fin_coprime_Pz hqp)
    have htot : ((q.totient : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.totient_prime hqp, Nat.cast_sub hqp.one_lt.le, Nat.cast_one]
    rw [htot] at h
    convert h using 2
    have hq0 : (q : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  have hsum : ∑ q ∈ Q, Tw a x q q ≤
      x / 2 * ∑ q ∈ Q, (1 / ((q : ℝ) - 1)) * (1 / Gf a q (√(Dl / q))) +
        ∑ q ∈ Q, ∑ d₁ ∈ (Pz a q).divisors.filter (fun d : ℕ => (d : ℝ) < √(Dl / q)),
          ∑ d₂ ∈ (Pz a q).divisors.filter (fun d : ℕ => (d : ℝ) < √(Dl / q)),
            |rem a x (q * Nat.lcm d₁ d₂)| := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hsel
  have hagg := error_aggregate a w z Dl (fun m => |rem a x m|) (fun m => abs_nonneg _)
  have hL3 : Real.log x ^ (3 : ℝ) = Real.log x ^ 3 := by exact_mod_cast Real.rpow_natCast _ 3
  have halg := fin_lower_algebra x (Tw a x 1 z) (Tw a x 1 w) (Vf a w) (Vf a z) _ Cf Cw
    (Real.log x ^ (3 : ℝ)) δ Q (fun q => Tw a x q q) (fun q => Gf a q (√(Dl / q)))
    (fun q => Vf a q) hx0.le (buchstab a x w z hwz) hsum (hagg.trans hWx) ?_
    (V_telescope a w z hwz) hstarx
  rotate_left
  · have := abs_le.1 hfixx
    linarith [this.1]
  -- now: x/2 (δ V z) - (Cf+Cw) x / L^3 ≤ Tz, with V z ≥ (κ/2)/log z = (5κ/2)/log x
  have hlogz : Real.log z = Real.log x / 5 := by
    rw [hzdef, Real.log_rpow hx0]; ring
  have hVlow : 5 * κ / 2 / Real.log x ≤ Vf a z := by
    rw [hlogz] at hVzx
    rw [div_le_iff₀ hl]
    nlinarith
  have hK : K ≤ Real.log x ^ 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ K by positivity)
    nlinarith [Real.sqrt_nonneg K]
  have hL3pos : 0 < Real.log x ^ (3 : ℝ) := Real.rpow_pos_of_pos hl _
  have herr : (Cf + Cw) * x / Real.log x ^ (3 : ℝ) ≤ 5 * δ * κ / 8 * x / Real.log x := by
    rw [hL3, div_le_div_iff₀ (by positivity) hl]
    have hCC : Cf + Cw ≤ |Cf| + |Cw| := add_le_add (le_abs_self _) (le_abs_self _)
    have hKdef : 8 * (|Cf| + |Cw|) / (5 * δ * κ) ≤ Real.log x ^ 2 := by linarith
    rw [div_le_iff₀ (by positivity)] at hKdef
    have hx' : 0 ≤ x := hx0.le
    calc (Cf + Cw) * x * Real.log x ≤ (|Cf| + |Cw|) * x * Real.log x := by gcongr
      _ ≤ 5 * δ * κ / 8 * x * Real.log x ^ 3 := by
        have : (|Cf| + |Cw|) * 8 ≤ Real.log x ^ 2 * (5 * δ * κ) := by linarith
        nlinarith [mul_pos hx0 hl]
  have hmain : 5 * δ * κ / 4 * x / Real.log x ≤ x / 2 * (δ * Vf a z) := by
    have := mul_le_mul_of_nonneg_left hVlow (show 0 ≤ x / 2 * δ by positivity)
    calc 5 * δ * κ / 4 * x / Real.log x = x / 2 * δ * (5 * κ / 2 / Real.log x) := by ring
      _ ≤ x / 2 * δ * Vf a z := this
      _ = x / 2 * (δ * Vf a z) := by ring
  have : 5 * δ * κ / 8 * x / Real.log x = 5 * δ * κ / 4 * x / Real.log x -
      5 * δ * κ / 8 * x / Real.log x := by ring
  linarith

/-- Eventually `(x^(1/5))² ≤ √(2x) / (log (2x))^B`. -/
private theorem fin_fifth_sq_le_upper_level (B : ℝ) :
    ∀ᶠ x : ℝ in atTop, (x ^ ((1 : ℝ) / 5)) ^ 2 ≤ √(2 * x) / Real.log (2 * x) ^ B := by
  have h2 : Tendsto (fun x : ℝ => 2 * x) atTop atTop := tendsto_id.const_mul_atTop two_pos
  have ho := h2.eventually ((isLittleO_log_rpow_rpow_atTop B
    (show (0 : ℝ) < 1 / 10 by norm_num)).bound (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [ho, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hx0 : 0 < x := by linarith
  have h2x : 1 < 2 * x := by linarith
  have hl : 0 < Real.log (2 * x) := Real.log_pos h2x
  have hlB : 0 < Real.log (2 * x) ^ B := Real.rpow_pos_of_pos hl B
  rw [Real.norm_of_nonneg hlB.le, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
    one_mul] at hx
  rw [le_div_iff₀ hlB, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le, Real.sqrt_eq_rpow]
  have hmono : x ^ ((1 : ℝ) / 5 * ((2 : ℕ) : ℝ)) ≤ (2 * x) ^ ((2 : ℝ) / 5) := by
    norm_num
    exact Real.rpow_le_rpow hx0.le (by linarith) (by norm_num)
  calc x ^ ((1 : ℝ) / 5 * ((2 : ℕ) : ℝ)) * Real.log (2 * x) ^ B
      ≤ (2 * x) ^ ((2 : ℝ) / 5) * (2 * x) ^ ((1 : ℝ) / 10) :=
        mul_le_mul hmono hx (by positivity) (by positivity)
    _ = (2 * x) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add (by linarith)]; norm_num

private theorem fin_upper (a : ℤ) (ha : Even a) (ha0 : a ≠ 0) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, Tw a (2 * x) 1 (x ^ ((1 : ℝ) / 5)) ≤ C * x / Real.log x := by
  obtain ⟨B, Cw, hB, hW⟩ := weighted_bv a 1 one_pos
  obtain ⟨CH, hH⟩ := H_asymp a ha ha0
  obtain ⟨hca, -⟩ := ca_spec a ha ha0
  have h2 : Tendsto (fun x : ℝ => 2 * x) atTop atTop := tendsto_id.const_mul_atTop two_pos
  refine ⟨10 / ca a + 2 * |Cw|, ?_⟩
  filter_upwards [h2.eventually hW, fin_fifth_sq_le_upper_level B, eventually_gt_atTop (1 : ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (10 * |CH| / ca a + 10))]
    with x hWx hlev hx1 hlog
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos hx1
  set z := x ^ ((1 : ℝ) / 5) with hzdef
  have hz1 : 1 < z := Real.one_lt_rpow hx1 (by norm_num)
  have hsel := selberg_upper a ha (2 * x) (by linarith) 1
    z z hz1 (Nat.coprime_one_left _)
  simp only [one_mul, Nat.totient_one, Nat.cast_one, mul_one] at hsel
  have hagg := fin_pair_aggregate a z z (fun m => |rem a (2 * x) m|) (fun m => abs_nonneg _)
  -- extend the range of the aggregated sum to the BV range
  have hext : ∑ m ∈ (Icc 1 ⌊z ^ 2⌋₊).filter (fun m : ℕ => Nat.Coprime m a.natAbs),
        (3 : ℝ) ^ (ArithmeticFunction.cardDistinctFactors m) * |rem a (2 * x) m| ≤
      ∑ m ∈ (Icc 1 ⌊√(2 * x) / Real.log (2 * x) ^ B⌋₊).filter
          (fun m : ℕ => Nat.Coprime m a.natAbs),
        (3 : ℝ) ^ (ArithmeticFunction.cardDistinctFactors m) * |rem a (2 * x) m| := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => by positivity)
    intro m hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_filter.1 hm
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hm1).1, ?_⟩, hm2⟩
    exact (Finset.mem_Icc.1 hm1).2.trans (Nat.floor_le_floor hlev)
  have hGH : Gf a z z = Hf a z := Gf_eq_Hf a z z le_rfl
  have hlogz : Real.log z = Real.log x / 5 := by rw [hzdef, Real.log_rpow hx0]; ring
  have hHlow : ca a * Real.log x / 10 ≤ Hf a z := by
    have h := abs_le.1 (hH z hz1.le)
    rw [hlogz] at h
    have hCH : CH ≤ |CH| := le_abs_self CH
    have h10 : 10 * |CH| / ca a ≤ Real.log x := by linarith
    rw [div_le_iff₀ hca] at h10
    nlinarith
  have hHpos : 0 < ca a * Real.log x / 10 := by positivity
  have hlog2 : Real.log x ≤ Real.log (2 * x) := Real.log_le_log hx0 (by linarith)
  have hL1 : Real.log (2 * x) ^ (1 : ℝ) = Real.log (2 * x) := Real.rpow_one _
  rw [hL1] at hWx
  have hmain : 2 * x / 2 / Gf a z z ≤ 10 / ca a * x / Real.log x := by
    rw [hGH, show 2 * x / 2 = x by ring]
    calc x / Hf a z ≤ x / (ca a * Real.log x / 10) :=
          div_le_div_of_nonneg_left hx0.le hHpos hHlow
      _ = 10 / ca a * x / Real.log x := by field_simp
  have herr : Cw * (2 * x) / Real.log (2 * x) ≤ 2 * |Cw| * x / Real.log x := by
    rw [div_le_div_iff₀ (by linarith) hl]
    calc Cw * (2 * x) * Real.log x ≤ |Cw| * (2 * x) * Real.log x := by
          gcongr; exact le_abs_self Cw
      _ ≤ |Cw| * (2 * x) * Real.log (2 * x) := by gcongr
      _ = 2 * |Cw| * x * Real.log (2 * x) := by ring
  have hsum := hsel.trans (add_le_add le_rfl (hagg.trans (hext.trans hWx)))
  calc Tw a (2 * x) 1 z ≤ 2 * x / 2 / Gf a z z + Cw * (2 * x) / Real.log (2 * x) := hsum
    _ ≤ 10 / ca a * x / Real.log x + 2 * |Cw| * x / Real.log x := add_le_add hmain herr
    _ = (10 / ca a + 2 * |Cw|) * x / Real.log x := by ring

open Classical in
/-- The counted set of the target theorem. -/
private def Sset (a : ℤ) (x : ℝ) : Finset ℕ :=
  (Finset.range (⌊x⌋₊ + 1)).filter (fun n : ℕ => n.Prime ∧
    ∀ q : ℕ, q.Prime → (q : ℝ) < x ^ ((1 : ℝ) / 5) → ¬ (q : ℤ) ∣ (n : ℤ) + a)

private theorem fin_count_lower (a : ℤ) (ha0 : a ≠ 0) (x : ℝ) (hx : 1 < x) :
    Tw a x 1 (x ^ ((1 : ℝ) / 5)) ≤
      ((Sset a x).card : ℝ) * Real.log x + a.natAbs * Real.log x := by
  classical
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos hx
  set A := (range (⌊x⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ ((1 : ℕ) : ℤ) ∣ (p : ℤ) + a ∧
      ∀ q ∈ sievePrimes a (x ^ ((1 : ℝ) / 5)), ¬ (q : ℤ) ∣ (p : ℤ) + a) with hA
  have hTw : Tw a x 1 (x ^ ((1 : ℝ) / 5)) = ∑ p ∈ A, Real.log p * (1 - p / x) := rfl
  have hw : ∀ p ∈ range (⌊x⌋₊ + 1), Real.log p * (1 - p / x) ≤ Real.log x := by
    intro p hp
    have hp' : (p : ℝ) ≤ x := by
      have := Finset.mem_range.1 hp
      exact (Nat.cast_le.2 (Nat.lt_succ_iff.1 this)).trans (Nat.floor_le hx0.le)
    rcases Nat.eq_zero_or_pos p with h0 | hpos
    · subst h0; simp [hl.le]
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpos
    have hlp : Real.log p ≤ Real.log x := Real.log_le_log (by linarith) hp'
    have hlp0 : 0 ≤ Real.log p := Real.log_nonneg hp1
    have h1 : 1 - p / x ≤ 1 := by
      have : 0 ≤ (p : ℝ) / x := by positivity
      linarith
    nlinarith
  have hw0 : ∀ p ∈ range (⌊x⌋₊ + 1), 0 ≤ Real.log p * (1 - p / x) := by
    intro p hp
    have hp' : (p : ℝ) ≤ x := by
      have := Finset.mem_range.1 hp
      exact (Nat.cast_le.2 (Nat.lt_succ_iff.1 this)).trans (Nat.floor_le hx0.le)
    have : (p : ℝ) / x ≤ 1 := by rw [div_le_one hx0]; exact hp'
    exact mul_nonneg (Real.log_natCast_nonneg p) (by linarith)
  have hsub : A \ Sset a x ⊆ a.natAbs.divisors := by
    intro p hp
    obtain ⟨hpA, hpS⟩ := Finset.mem_sdiff.1 hp
    obtain ⟨hpr, hpp, -, hsieve⟩ := Finset.mem_filter.1 hpA
    have hnot : ¬ ∀ q : ℕ, q.Prime → (q : ℝ) < x ^ ((1 : ℝ) / 5) → ¬ (q : ℤ) ∣ (p : ℤ) + a := by
      intro h
      exact hpS (Finset.mem_filter.2 ⟨hpr, hpp, h⟩)
    simp only [not_forall, not_not] at hnot
    obtain ⟨q, hq, hqz, hqd⟩ := hnot
    have hqa : (q : ℤ) ∣ a := by
      by_contra hqa
      exact hsieve q (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_ceil.2 hqz), hq, hqa, hqz⟩)
        hqd
    have hqp : (q : ℤ) ∣ (p : ℤ) := by
      have := dvd_sub hqd hqa
      simpa using this
    have hqp' : q ∣ p := Int.natCast_dvd_natCast.1 hqp
    have hqeq : q = p := ((Nat.prime_dvd_prime_iff_eq hq hpp).1 hqp')
    subst hqeq
    exact Nat.mem_divisors.2 ⟨Int.natCast_dvd.1 hqa, Int.natAbs_ne_zero.2 ha0⟩
  have hSA : Sset a x ⊆ A := by
    intro p hp
    obtain ⟨hpr, hpp, hall⟩ := Finset.mem_filter.1 hp
    refine Finset.mem_filter.2 ⟨hpr, hpp, by simp, fun q hq => ?_⟩
    obtain ⟨-, hq, -, hqz⟩ := Finset.mem_filter.1 hq
    exact hall q hq hqz
  have hsplit : ∑ p ∈ A, Real.log p * (1 - p / x) =
      ∑ p ∈ Sset a x, Real.log p * (1 - p / x) + ∑ p ∈ A \ Sset a x, Real.log p * (1 - p / x) :=
    by rw [add_comm]; exact (Finset.sum_sdiff hSA).symm
  have hArange : A ⊆ range (⌊x⌋₊ + 1) := Finset.filter_subset _ _
  have h1 : ∑ p ∈ Sset a x, Real.log p * (1 - p / x) ≤ ((Sset a x).card : ℝ) * Real.log x := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun p hp => hw p (hArange (hSA hp))
  have h2 : ∑ p ∈ A \ Sset a x, Real.log p * (1 - p / x) ≤ a.natAbs * Real.log x := by
    calc ∑ p ∈ A \ Sset a x, Real.log p * (1 - p / x) ≤ ((A \ Sset a x).card : ℝ) * Real.log x := by
          rw [← nsmul_eq_mul]
          exact Finset.sum_le_card_nsmul _ _ _ fun p hp =>
            hw p (hArange (Finset.sdiff_subset hp))
      _ ≤ a.natAbs * Real.log x := by
          gcongr
          exact_mod_cast (Finset.card_le_card hsub).trans (Nat.card_divisors_le_self _)
  rw [hTw, hsplit]
  linarith

private theorem fin_count_upper (a : ℤ) (x : ℝ) (hx : 1 < x) :
    ((Sset a x).card : ℝ) ≤ √x + 1 + 4 / Real.log x * Tw a (2 * x) 1 (x ^ ((1 : ℝ) / 5)) := by
  classical
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos hx
  set S₁ := (Sset a x).filter (fun p : ℕ => (p : ℝ) ≤ √x)
  set S₂ := (Sset a x).filter (fun p : ℕ => ¬ (p : ℝ) ≤ √x)
  have hcard : ((Sset a x).card : ℝ) = S₁.card + S₂.card := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not _).symm
  have h1 : (S₁.card : ℝ) ≤ √x + 1 := by
    have hsub : S₁ ⊆ range (⌊√x⌋₊ + 1) := by
      intro p hp
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor (Finset.mem_filter.1 hp).2))
    calc (S₁.card : ℝ) ≤ ((range (⌊√x⌋₊ + 1)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ = ⌊√x⌋₊ + 1 := by rw [Finset.card_range]; push_cast; ring
      _ ≤ √x + 1 := by gcongr; exact Nat.floor_le (Real.sqrt_nonneg x)
  set A := (range (⌊2 * x⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ ((1 : ℕ) : ℤ) ∣ (p : ℤ) + a ∧
      ∀ q ∈ sievePrimes a (x ^ ((1 : ℝ) / 5)), ¬ (q : ℤ) ∣ (p : ℤ) + a) with hA
  have hTw : Tw a (2 * x) 1 (x ^ ((1 : ℝ) / 5)) = ∑ p ∈ A, Real.log p * (1 - p / (2 * x)) := rfl
  have hS₂A : S₂ ⊆ A := by
    intro p hp
    obtain ⟨hpS, -⟩ := Finset.mem_filter.1 hp
    obtain ⟨hpr, hpp, hall⟩ := Finset.mem_filter.1 hpS
    have hpx : p ≤ ⌊x⌋₊ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hpr)
    have hfl : ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := Nat.floor_le_floor (by linarith)
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hpx.trans hfl)), hpp,
      by simp, fun q hq => ?_⟩
    obtain ⟨-, hq, -, hqz⟩ := Finset.mem_filter.1 hq
    exact hall q hq hqz
  have hw0 : ∀ p ∈ A, 0 ≤ Real.log p * (1 - p / (2 * x)) := by
    intro p hp
    have hp' : (p : ℝ) ≤ 2 * x := by
      have := Finset.mem_range.1 (Finset.mem_filter.1 hp).1
      exact (Nat.cast_le.2 (Nat.lt_succ_iff.1 this)).trans (Nat.floor_le (by linarith))
    have : (p : ℝ) / (2 * x) ≤ 1 := by rw [div_le_one (by linarith)]; exact hp'
    exact mul_nonneg (Real.log_natCast_nonneg p) (by linarith)
  have hlow : ∀ p ∈ S₂, Real.log x / 4 ≤ Real.log p * (1 - p / (2 * x)) := by
    intro p hp
    obtain ⟨hpS, hps⟩ := Finset.mem_filter.1 hp
    have hpx : (p : ℝ) ≤ x := by
      have := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hpS).1)
      exact (Nat.cast_le.2 this).trans (Nat.floor_le hx0.le)
    rw [not_le] at hps
    have hsq0 : 0 < √x := Real.sqrt_pos.2 hx0
    have hlp : Real.log x / 2 ≤ Real.log p := by
      have := Real.log_le_log hsq0 hps.le
      rw [Real.log_sqrt hx0.le] at this
      exact this
    have hfac : 1 / 2 ≤ 1 - p / (2 * x) := by
      have : (p : ℝ) / (2 * x) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    nlinarith
  have h2 : (S₂.card : ℝ) * (Real.log x / 4) ≤ Tw a (2 * x) 1 (x ^ ((1 : ℝ) / 5)) := by
    rw [hTw, ← nsmul_eq_mul]
    calc S₂.card • (Real.log x / 4) ≤ ∑ p ∈ S₂, Real.log p * (1 - p / (2 * x)) :=
          Finset.card_nsmul_le_sum _ _ _ hlow
      _ ≤ ∑ p ∈ A, Real.log p * (1 - p / (2 * x)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hS₂A fun p hp _ => hw0 p hp
  have h2' : (S₂.card : ℝ) ≤ 4 / Real.log x * Tw a (2 * x) 1 (x ^ ((1 : ℝ) / 5)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl]
    linarith
  rw [hcard]
  linarith

open Classical in
private theorem final (a : ℤ) (ha : Even a) (ha0 : a ≠ 0) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ < C₂ ∧ ∀ᶠ x : ℝ in atTop,
      C₁ * x / Real.log x ^ 2 <
          (((Finset.range (⌊x⌋₊ + 1)).filter (fun n : ℕ => n.Prime ∧
            ∀ q : ℕ, q.Prime → (q : ℝ) < x ^ ((1 : ℝ) / 5) →
              ¬ (q : ℤ) ∣ (n : ℤ) + a)).card : ℝ) ∧
        (((Finset.range (⌊x⌋₊ + 1)).filter (fun n : ℕ => n.Prime ∧
            ∀ q : ℕ, q.Prime → (q : ℝ) < x ^ ((1 : ℝ) / 5) →
              ¬ (q : ℤ) ∣ (n : ℤ) + a)).card : ℝ) < C₂ * x / Real.log x ^ 2 := by
  obtain ⟨c, hc, hlow⟩ := fin_lower a ha ha0
  obtain ⟨C, hup⟩ := fin_upper a ha ha0
  refine ⟨min (c / 4) 1, 4 * |C| + 3, by positivity, ?_, ?_⟩
  · have : min (c / 4) 1 ≤ 1 := min_le_right _ _
    have : 0 ≤ |C| := abs_nonneg C
    linarith
  -- growth facts: (log x)^2 is small compared with √x
  have ho := (isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (show (0 : ℝ) < 1 / 8 by norm_num)
  have hgrow : Tendsto (fun x : ℝ => √x) atTop atTop := by
    simpa [Real.sqrt_eq_rpow] using tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [hlow, hup, ho, eventually_gt_atTop (1 : ℝ),
    hgrow.eventually (eventually_ge_atTop (8 * (a.natAbs : ℝ) / c + 8))] with x hlx hux hox hx1 hsq
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos hx1
  have hL2 : 0 < Real.log x ^ 2 := by positivity
  have hsx : 0 < √x := Real.sqrt_pos.2 hx0
  have hxsq : √x * √x = x := Real.mul_self_sqrt hx0.le
  -- (log x)^2 ≤ √x / 8
  have hlog2 : Real.log x ^ 2 ≤ √x / 8 := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hl.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), ← Real.sqrt_eq_rpow] at hox
    have : Real.log x ^ (2 : ℝ) = Real.log x ^ 2 := by exact_mod_cast Real.rpow_natCast _ 2
    rw [this] at hox
    linarith
  have hS : ((Finset.range (⌊x⌋₊ + 1)).filter (fun n : ℕ => n.Prime ∧
      ∀ q : ℕ, q.Prime → (q : ℝ) < x ^ ((1 : ℝ) / 5) → ¬ (q : ℤ) ∣ (n : ℤ) + a)) = Sset a x := rfl
  rw [hS]
  constructor
  · have h1 := fin_count_lower a ha0 x hx1
    have hcard : c * x / Real.log x ≤ ((Sset a x).card : ℝ) * Real.log x + a.natAbs * Real.log x :=
      hlx.trans h1
    -- divide by log x
    have hcard' : c * x / Real.log x ^ 2 - a.natAbs ≤ ((Sset a x).card : ℝ) := by
      have : c * x / Real.log x ^ 2 = (c * x / Real.log x) / Real.log x := by ring
      rw [this, sub_le_iff_le_add, div_le_iff₀ hl]
      linarith
    -- the constant |a| is negligible
    have hbig : (a.natAbs : ℝ) < c / 2 * x / Real.log x ^ 2 := by
      rw [lt_div_iff₀ hL2]
      have ha8 : 8 * (a.natAbs : ℝ) ≤ c * (√x - 8) := by
        have := (div_le_iff₀ hc).1 (show 8 * (a.natAbs : ℝ) / c ≤ √x - 8 by linarith)
        linarith
      have hA : 0 ≤ (a.natAbs : ℝ) := Nat.cast_nonneg _
      nlinarith [mul_nonneg hA hL2.le]
    have hmin : min (c / 4) 1 * x / Real.log x ^ 2 ≤ c / 4 * x / Real.log x ^ 2 := by
      gcongr; exact min_le_left _ _
    have : c * x / Real.log x ^ 2 = c / 4 * x / Real.log x ^ 2 + c / 4 * x / Real.log x ^ 2 +
        c / 2 * x / Real.log x ^ 2 := by ring
    have hpos : 0 < c / 4 * x / Real.log x ^ 2 := by positivity
    linarith
  · have h1 := fin_count_upper a x hx1
    have hT : 4 / Real.log x * Tw a (2 * x) 1 (x ^ ((1 : ℝ) / 5)) ≤ 4 * |C| * x / Real.log x ^ 2
        := by
      calc 4 / Real.log x * Tw a (2 * x) 1 (x ^ ((1 : ℝ) / 5)) ≤ 4 / Real.log x * (C * x /
          Real.log x) :=
            mul_le_mul_of_nonneg_left hux (by positivity)
        _ = 4 * C * x / Real.log x ^ 2 := by ring
        _ ≤ 4 * |C| * x / Real.log x ^ 2 := by gcongr; exact le_abs_self C
    have hsmall : √x + 1 < 3 * x / Real.log x ^ 2 := by
      rw [lt_div_iff₀ hL2]
      have h8 : 8 ≤ √x := by
        have : 0 ≤ 8 * (a.natAbs : ℝ) / c := by positivity
        linarith
      nlinarith
    have : (4 * |C| + 3) * x / Real.log x ^ 2 = 4 * |C| * x / Real.log x ^ 2 +
        3 * x / Real.log x ^ 2 := by ring
    linarith

end Conclusion

end SiftedShiftedPrimes

end

open Classical in
/-- **Order of magnitude of the sifted shifted primes.** Let $a$ be a nonzero even integer, and
for real $x$ let $S(x)$ be the number of primes $n \le x$ such that no prime $q < x^{1/5}$ divides
$n + a$. There are constants $0 < C_1 < C_2$ such that
$C_1 x / (\log x)^2 < S(x) < C_2 x / (\log x)^2$ for all sufficiently large $x$.

Source: Angel Calzado, *A Bombieri-Vinogradov Result to Address the Parity
Problem*, INTEGERS 26 (2026), Article A117, Lemma 6
(`integers-2026-A117-lem-6`). -/
public theorem calzado_shifted_primes_sifted_asymp (a : ℤ) (ha : Even a)
    (ha0 : a ≠ 0) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ < C₂ ∧ ∀ᶠ x : ℝ in atTop,
      C₁ * x / Real.log x ^ 2 <
          (((Finset.range (⌊x⌋₊ + 1)).filter (fun n : ℕ => n.Prime ∧
            ∀ q : ℕ, q.Prime → (q : ℝ) < x ^ ((1 : ℝ) / 5) →
              ¬ (q : ℤ) ∣ (n : ℤ) + a)).card : ℝ) ∧
        (((Finset.range (⌊x⌋₊ + 1)).filter (fun n : ℕ => n.Prime ∧
            ∀ q : ℕ, q.Prime → (q : ℝ) < x ^ ((1 : ℝ) / 5) →
              ¬ (q : ℤ) ∣ (n : ℤ) + a)).card : ℝ) < C₂ * x / Real.log x ^ 2 :=
  SiftedShiftedPrimes.final a ha ha0

end MetaMathlibExt
