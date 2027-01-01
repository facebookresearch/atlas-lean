/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.PowerSeries.Inverse
import MathlibExt.Combinatorics.Enumerative.RiordanArraySum

/-!
# Inversion of an implicit Riordan array sum

The coefficient of a power series is recovered from the coefficients of its
transform under an implicit Riordan array.

Statements from Yassine Otmani, *The 2-Pascal Triangle and a Related Riordan Array*,
Journal of Integer Sequences 28 (2025), Article 25.3.5.
-/

open PowerSeries

namespace MetaMathlibExt

/-- The product rule for `X * u`, for a power series `u` over a commutative semiring:
`(X * u)' = u + X * u'`. -/
private theorem derivative_X_mul {R : Type*} [CommSemiring R] (u : PowerSeries R) :
    derivative (X * u) = u + X * derivative u := by
  have hL := PowerSeries.derivative.leibniz X u
  rw [PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul, mul_one, add_comm] at hL
  exact hL

/-- The `r = 0` case of the δ-lemma, direct. -/
private theorem delta_zero {K : Type*} [Field K] (u : PowerSeries K)
    (hu : constantCoeff u ≠ 0) :
    coeff 0 (u⁻¹ * derivative (X * u)) = 1 := by
  have hvu : u⁻¹ * u = 1 := PowerSeries.inv_mul_cancel u hu
  have h0 : constantCoeff (u⁻¹ * derivative (X * u)) = 1 := by
    rw [derivative_X_mul, mul_add, map_add]
    have e1 : constantCoeff (u⁻¹ * u) = 1 := by rw [hvu, map_one]
    have e2 : constantCoeff (u⁻¹ * (X * derivative u)) = 0 := by
      rw [show u⁻¹ * (X * derivative u) = X * (u⁻¹ * derivative u) by ring,
        map_mul, constantCoeff_X, zero_mul]
    rw [e1, e2, add_zero]
  rw [← h0, coeff_zero_eq_constantCoeff_apply]

/-- `PowerSeries.map` commutes with the formal derivative. -/
private theorem map_derivative {A B : Type*} [CommRing A] [CommRing B] (e : A →+* B)
    (S : PowerSeries A) :
    PowerSeries.map e (derivative S) = derivative (PowerSeries.map e S) := by
  ext n
  simp only [coeff_map, coeff_derivative, map_mul, map_add, map_natCast, map_one]

/-- Scaled vanishing for the ψ-residue, division-free. -/
private theorem psi_scaled {R : Type*} [CommRing R]
    (ψ : PowerSeries R) (s : ℕ) :
    ((s + 1 : ℕ) : R) * coeff (s + 1) (ψ ^ s * (ψ - X * derivative ψ)) = 0 := by
  have hexp : ψ ^ s * (ψ - X * derivative ψ)
      = ψ ^ (s + 1) - X * (ψ ^ s * derivative ψ) := by
    rw [pow_succ]
    ring
  have hder : derivative (ψ ^ (s + 1))
      = C ((s + 1 : ℕ) : R) * (ψ ^ s * derivative ψ) := by
    have h := PowerSeries.derivative_pow ψ (s + 1)
    rw [Nat.add_sub_cancel] at h
    have hC : ((s + 1 : ℕ) : PowerSeries R) = C ((s + 1 : ℕ) : R) :=
      (map_natCast _ _).symm
    rw [hC] at h
    linear_combination h
  have hcoeff : coeff s (derivative (ψ ^ (s + 1)))
      = ((s + 1 : ℕ) : R) * coeff (s + 1) (ψ ^ (s + 1)) := by
    rw [coeff_derivative]
    push_cast
    ring
  have hbridge : coeff s (derivative (ψ ^ (s + 1)))
      = ((s + 1 : ℕ) : R) * coeff s (ψ ^ s * derivative ψ) := by
    rw [hder, coeff_C_mul]
  rw [hexp, map_sub, coeff_succ_X_mul]
  linear_combination hbridge - hcoeff

/-- The universal ψ series. -/
private noncomputable def univPsi : PowerSeries (MvPolynomial ℕ ℤ) :=
  mk (fun i => MvPolynomial.X i)

/-- The unscaled ψ-vanishing over the universal domain. -/
private theorem psi_universal (s : ℕ) :
    coeff (s + 1) (univPsi ^ s * (univPsi - X * derivative univPsi)) = 0 := by
  simpa [Nat.cast_add_one_ne_zero] using psi_scaled univPsi s

/-- Vanishing of `[tˢ⁺¹](ψˢ(ψ-Xψ'))`, by transport. Needs no hypothesis on `ψ`. -/
private theorem psi_vanish {K : Type*} [Field K] (ψ : PowerSeries K) (s : ℕ) :
    coeff (s + 1) (ψ ^ s * (ψ - X * derivative ψ)) = 0 := by
  let e : MvPolynomial ℕ ℤ →+* K :=
    MvPolynomial.eval₂Hom (Int.castRingHom K) (fun i => coeff i ψ)
  have hmapU : PowerSeries.map e univPsi = ψ := by
    ext n
    have hcn : coeff n univPsi = MvPolynomial.X n := coeff_mk n _
    rw [coeff_map, hcn]
    change MvPolynomial.eval₂Hom (Int.castRingHom K) (fun i => coeff i ψ)
      (MvPolynomial.X n) = _
    rw [MvPolynomial.eval₂Hom_X']
  have hLHS : PowerSeries.map e (univPsi ^ s * (univPsi - X * derivative univPsi))
      = ψ ^ s * (ψ - X * derivative ψ) := by
    rw [map_mul, map_pow, map_sub, map_mul, map_X, map_derivative, hmapU]
  have hcongr := congrArg (coeff (s + 1)) hLHS
  rw [coeff_map, psi_universal, map_zero] at hcongr
  exact hcongr.symm

/-- If `ψ(0) ≠ 0` and `φ = Xψ⁻¹`, then `ψ²φ' = ψ - Xψ'`. -/
private theorem phi_sq_deriv {K : Type*} [Field K] (ψ : PowerSeries K)
    (hψ : constantCoeff ψ ≠ 0) :
    ψ ^ 2 * derivative (X * ψ⁻¹) = ψ - X * derivative ψ := by
  have hUψ : ψ⁻¹ * ψ = 1 := PowerSeries.inv_mul_cancel ψ hψ
  have hU' : derivative (ψ⁻¹) = -((ψ⁻¹) ^ 2 * derivative ψ) := by
    rw [PowerSeries.derivative_inv', neg_mul]
  have hUψ2 : (ψ⁻¹) ^ 2 * ψ ^ 2 = 1 := by
    rw [← mul_pow, hUψ, one_pow]
  rw [derivative_X_mul, hU']
  calc ψ ^ 2 * (ψ⁻¹ + X * -((ψ⁻¹) ^ 2 * derivative ψ))
      = ψ * (ψ⁻¹ * ψ) - X * derivative ψ * ((ψ⁻¹) ^ 2 * ψ ^ 2) := by ring
    _ = ψ - X * derivative ψ := by rw [hUψ, hUψ2, mul_one, mul_one]

/-- For a power series `u` over a field with `u(0) ≠ 0`, the inverse has nonzero constant
term and inverting it recovers `u`. -/
private theorem constantCoeff_inv_ne_zero_and_inv_inv {K : Type*} [Field K] (u : PowerSeries K)
    (hu : constantCoeff u ≠ 0) : constantCoeff u⁻¹ ≠ 0 ∧ (u⁻¹)⁻¹ = u := by
  have hi : constantCoeff u⁻¹ ≠ 0 := by simpa using hu
  exact ⟨hi, (PowerSeries.inv_eq_iff_mul_eq_one hi).mpr (PowerSeries.mul_inv_cancel u hu)⟩

/-- If `u(0) ≠ 0`, then `[t^r]((u⁻¹)^(r+1) · (X·u)') = 1` when `r = 0`, and `0` otherwise. -/
private theorem delta_general {K : Type*} [Field K] (u : PowerSeries K)
    (hu : constantCoeff u ≠ 0) (r : ℕ) :
    coeff r ((u⁻¹ ^ (r + 1)) * derivative (X * u)) = if r = 0 then 1 else 0 := by
  rcases r with _ | s
  · rw [ite_eq_left rfl]
    simpa using delta_zero u hu
  · rw [ite_eq_right (Nat.succ_ne_zero s)]
    change coeff (s + 1) ((u⁻¹ ^ (s + 2)) * derivative (X * u)) = 0
    obtain ⟨hi, hii⟩ := constantCoeff_inv_ne_zero_and_inv_inv u hu
    have hφ := phi_sq_deriv u⁻¹ hi
    rw [hii] at hφ
    rw [pow_add, mul_assoc, hφ, psi_vanish]

/-- Shifting a coefficient past `(X * c) ^ k`: for power series `c`, `B` over a commutative
semiring and natural numbers `k`, `n`, `[tⁿ]((X·c)ᵏ·B)` is `[tⁿ⁻ᵏ](cᵏ·B)` when `k ≤ n`, and
`0` when `n < k`. -/
private theorem coeff_X_mul_pow_mul {R : Type*} [CommSemiring R] (c B : PowerSeries R)
    (k n : ℕ) :
    coeff n ((X * c) ^ k * B) = if k ≤ n then coeff (n - k) (c ^ k * B) else 0 := by
  rw [mul_pow, mul_assoc, coeff_X_pow_mul']

/-- For a power series `g` over a field with `g(0) ≠ 0` and natural numbers `n`, `k`,
the degree-`n` coefficient of `(Xg)' (g⁻¹)ⁿ⁺¹ (Xg)ᵏ` is `1` if `k = n` and `0` otherwise. -/
private theorem coeff_kernel_mul_pow {K : Type*} [Field K] (g : PowerSeries K)
    (hg : constantCoeff g ≠ 0) (n k : ℕ) :
    coeff n ((derivative (X * g) * g⁻¹ ^ (n + 1)) * (X * g) ^ k) = if k = n then 1 else 0 := by
  rw [mul_comm _ ((X * g) ^ k), coeff_X_mul_pow_mul]
  by_cases hk : k ≤ n
  · have hpow : g ^ k * g⁻¹ ^ (n + 1) = g⁻¹ ^ (n - k + 1) := by
      rw [show n + 1 = k + (n - k + 1) by omega, pow_add, ← mul_assoc, ← mul_pow,
        PowerSeries.mul_inv_cancel g hg, one_pow, one_mul]
    rw [ite_eq_left hk, mul_left_comm, hpow, mul_comm (derivative _), delta_general g hg]
    simp only [show n - k = 0 ↔ k = n by omega]
  · rw [ite_eq_right hk, ite_eq_right (by omega : k ≠ n)]

/-- Step B: if `g(0) ≠ 0`, `[t^n]b` is recovered from `b(h)` via the kernel `h'/gⁿ⁺¹`. -/
private theorem stepB {K : Type*} [Field K] (g b : PowerSeries K)
    (hg : constantCoeff g ≠ 0) (n : ℕ) :
    coeff n b
      = coeff n ((derivative (X * g) * g⁻¹ ^ (n + 1)) * b.subst (X * g)) := by
  have hh0 : constantCoeff (X * g) = 0 := by simp
  rw [← MetaMathlibExt.riordan_array_sum_eq_coeff_subst _ _ b hh0 n]
  simp_rw [coeff_kernel_mul_pow g hg]
  simp [ite_mul]

/-- Diagonal identity: if `ψ(0) ≠ 0` and `φ = Xψ⁻¹`, substituting `φ` into the diagonal
series `∑ᵢ [tⁱ](Jψⁱ) tⁱ` gives `Jψ(ψ - Xψ')⁻¹`. -/
private theorem diag_subst {K : Type*} [Field K] (ψ J : PowerSeries K)
    (hψ : constantCoeff ψ ≠ 0) :
    subst (X * ψ⁻¹) (mk (fun i => coeff i (J * ψ ^ i)))
      = J * ψ * (ψ - X * derivative ψ)⁻¹ := by
  obtain ⟨hi, hii⟩ := constantCoeff_inv_ne_zero_and_inv_inv ψ hψ
  have hψX : constantCoeff (ψ - X * derivative ψ) ≠ 0 := by simpa using hψ
  have hW (j : ℕ) : derivative (X * ψ⁻¹) * ψ ^ (j + 1) *
      (J * ψ * (ψ - X * derivative ψ)⁻¹) = J * ψ ^ j := by
    linear_combination J * ψ ^ j * (ψ - X * derivative ψ)⁻¹ * phi_sq_deriv ψ hψ +
      J * ψ ^ j * PowerSeries.inv_mul_cancel _ hψX
  -- Both sides have the same transformed coefficients, so their difference vanishes.
  refine sub_eq_zero.mp (PowerSeries.ext fun n => ?_)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h := stepB ψ⁻¹ (mk fun i => coeff i (J * ψ ^ i)) hi n
    rw [hii, coeff_mk, ← hW n, eq_comm, ← sub_eq_zero, ← map_sub, ← mul_sub, coeff_mul,
      Finset.sum_eq_single (0, n)] at h
    · simpa [hψ] using h
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.mem_antidiagonal] at hij
      rw [ih j (by grind), map_zero, mul_zero]
    · simp

/-- Splitting the inverse of `fψᵏ⁺¹`. -/
private theorem inv_f_mul_psi_pow {K : Type*} [Field K] (f ψ : PowerSeries K) (k : ℕ) :
    (f * ψ ^ (k + 1))⁻¹ = f⁻¹ * (ψ⁻¹) ^ (k + 1) := by
  rw [PowerSeries.mul_inv_rev, ← PowerSeries.inv_pow, mul_comm]

/-- The ψ-kernel cancels the diagonal value. -/
private theorem Hker_mul_diag {K : Type*} [Field K] (f ψ J : PowerSeries K)
    (hψ : constantCoeff ψ ≠ 0) :
    ((ψ - X * derivative ψ) * f⁻¹ * ψ⁻¹)
      * (J * ψ * (ψ - X * derivative ψ)⁻¹) = J * f⁻¹ := by
  have hψX : constantCoeff (ψ - X * derivative ψ) ≠ 0 := by
    have e : constantCoeff (ψ - X * derivative ψ) = constantCoeff ψ := by
      rw [map_sub, map_mul, constantCoeff_X, zero_mul, sub_zero]
    rw [e]; exact hψ
  have e1 : (ψ - X * derivative ψ) * (ψ - X * derivative ψ)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ hψX
  have e3 : ψ⁻¹ * ψ = 1 := PowerSeries.inv_mul_cancel _ hψ
  have e : ((ψ - X * derivative ψ) * f⁻¹ * ψ⁻¹)
        * (J * ψ * (ψ - X * derivative ψ)⁻¹)
      = (J * f⁻¹) * (((ψ - X * derivative ψ) * (ψ - X * derivative ψ)⁻¹)
        * (ψ⁻¹ * ψ)) := by ring
  rw [e, e1, e3]
  simp

/-- Main proof, with `h` and `a` unfolded. -/
private theorem main_proof {K : Type*} [Field K] (f ψ g b : PowerSeries K)
    (hf : constantCoeff f ≠ 0) (hψ : constantCoeff ψ ≠ 0)
    (hg : constantCoeff g ≠ 0) (n : ℕ) :
    coeff n b = ∑ k ∈ Finset.range (n + 1),
      coeff (n - k) ((ψ - X * derivative ψ) * derivative (X * g)
        * (f * ψ ^ (k + 1))⁻¹ * g⁻¹ ^ (n + 1))
      * coeff k (f * ψ ^ k * b.subst (X * g)) := by
  have hφ0 : constantCoeff (X * ψ⁻¹) = 0 := by simp
  have hB := stepB g b hg n
  rw [hB]
  have hker : ∀ k, (ψ - X * derivative ψ) * derivative (X * g)
        * (f * ψ ^ (k + 1))⁻¹ * g⁻¹ ^ (n + 1)
      = (((ψ - X * derivative ψ) * f⁻¹ * ψ⁻¹)
          * (derivative (X * g) * g⁻¹ ^ (n + 1))) * (ψ⁻¹) ^ k := by
    intro k
    rw [inv_f_mul_psi_pow f ψ k, pow_succ']
    ring
  have hshift : ∀ k ∈ Finset.range (n + 1),
      coeff (n - k) ((ψ - X * derivative ψ) * derivative (X * g)
        * (f * ψ ^ (k + 1))⁻¹ * g⁻¹ ^ (n + 1))
      = coeff n ((((ψ - X * derivative ψ) * f⁻¹ * ψ⁻¹)
        * (derivative (X * g) * g⁻¹ ^ (n + 1))) * (X * ψ⁻¹) ^ k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hkle : k ≤ n := by omega
    rw [hker k, mul_comm _ ((X * ψ⁻¹) ^ k), coeff_X_mul_pow_mul, ite_eq_left hkle,
      mul_comm _ ((ψ⁻¹) ^ k)]
  have hD : ∀ k, coeff k (f * ψ ^ k * b.subst (X * g))
      = coeff k (mk (fun i => coeff i ((f * b.subst (X * g)) * ψ ^ i))) := by
    intro k
    rw [coeff_mk]
    congr 1
    ring
  have hR := MetaMathlibExt.riordan_array_sum_eq_coeff_subst
    (((ψ - X * derivative ψ) * f⁻¹ * ψ⁻¹) * (derivative (X * g) * g⁻¹ ^ (n + 1)))
    (X * ψ⁻¹)
    (mk (fun i => coeff i ((f * b.subst (X * g)) * ψ ^ i))) hφ0 n
  have hdiag := diag_subst ψ (f * b.subst (X * g)) hψ
  rw [hdiag] at hR
  have hHW : (((ψ - X * derivative ψ) * f⁻¹ * ψ⁻¹)
      * (derivative (X * g) * g⁻¹ ^ (n + 1)))
      * ((f * b.subst (X * g)) * ψ * (ψ - X * derivative ψ)⁻¹)
      = (derivative (X * g) * g⁻¹ ^ (n + 1)) * b.subst (X * g) := by
    have h1 := Hker_mul_diag f ψ (f * b.subst (X * g)) hψ
    have e : (((ψ - X * derivative ψ) * f⁻¹ * ψ⁻¹)
          * (derivative (X * g) * g⁻¹ ^ (n + 1)))
          * ((f * b.subst (X * g)) * ψ * (ψ - X * derivative ψ)⁻¹)
        = (derivative (X * g) * g⁻¹ ^ (n + 1))
          * (((ψ - X * derivative ψ) * f⁻¹ * ψ⁻¹)
            * ((f * b.subst (X * g)) * ψ * (ψ - X * derivative ψ)⁻¹)) := by
      ring
    rw [e, h1]
    have hff : f * f⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hf
    have e2 : (f * b.subst (X * g)) * f⁻¹ = b.subst (X * g) := by
      calc (f * b.subst (X * g)) * f⁻¹
          = b.subst (X * g) * (f * f⁻¹) := by ring
        _ = b.subst (X * g) := by rw [hff, mul_one]
    rw [e2]
  rw [hHW] at hR
  rw [← hR]
  apply Finset.sum_congr rfl
  intro k hk
  rw [hshift k hk, hD k]

/-- **Inversion of an implicit Riordan array sum.** Write $[t^m]F$ for the coefficient of $t^m$
in a power series $F$ and $F'$ for its formal derivative. Let $K$ be a field and let $f$,
$\psi$, $g$, $b$ be power series over $K$ with $f(0) \ne 0$, $\psi(0) \ne 0$ and $g(0) \ne 0$.
Put $h(t) = t\,g(t)$ and, for $m \in \mathbb{N}$, $a_m = [t^m]\,f(t)\,\psi(t)^m\,b(h(t))$. Then
for every $n \in \mathbb{N}$,

$$[t^n]\,b = \sum_{k=0}^{n} \left([t^{n-k}]\,
\frac{(\psi - t\psi')\,h'}{f\,\psi^{k+1}\,g^{n+1}}\right) a_k.$$

The paper writes the factor $1/g^{n+1}$ as $t^{n+1}/h(t)^{n+1}$ and does not state the
hypothesis $f(0) \ne 0$, which $1/f$ needs.

Source: Yassine Otmani, *The 2-Pascal Triangle and a Related Riordan Array*, Journal of
Integer Sequences 28 (2025), Article 25.3.5, Theorem 47 (`jis-2025-25.3.5-thm-47`). -/
public theorem implicit_riordan_sum_inverse {K : Type*} [Field K]
    (f ψ g b : PowerSeries K) (hf : constantCoeff f ≠ 0) (hψ : constantCoeff ψ ≠ 0)
    (hg : constantCoeff g ≠ 0) (n : ℕ) :
    let h := X * g
    let a : ℕ → K := fun m => coeff m (f * ψ ^ m * b.subst h)
    coeff n b = ∑ k ∈ Finset.range (n + 1),
      coeff (n - k) ((ψ - X * derivative ψ) * derivative h * (f * ψ ^ (k + 1))⁻¹ *
        g⁻¹ ^ (n + 1)) * a k := by
  intro h a
  exact main_proof f ψ g b hf hψ hg n

end MetaMathlibExt
