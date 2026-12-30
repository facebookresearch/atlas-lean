/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Cyclotomic.RealCyclotomicPolynomial
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace MetaMathlibExt

/-- The canonical primitive `n`-th root of unity `ζₙ = exp (2 * π * I / n)`. -/
private noncomputable def zeta (n : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ))

private lemma zeta_isPrimitiveRoot (n : ℕ) (hn : n ≠ 0) :
    IsPrimitiveRoot (zeta n) n :=
  Complex.isPrimitiveRoot_exp n hn

private lemma zeta_ne_zero (n : ℕ) : zeta n ≠ 0 :=
  Complex.exp_ne_zero _

private lemma zeta_norm (n : ℕ) : ‖zeta n‖ = 1 := by
  have harg : (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ))
      = ((2 * Real.pi / n : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  unfold zeta
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Complex conjugation fixes `ζₙ` up to inversion: `conj ζ = ζ⁻¹`. -/
private lemma zeta_conj (n : ℕ) :
    (starRingEnd ℂ) (zeta n) = (zeta n)⁻¹ :=
  (Complex.inv_eq_conj (zeta_norm n)).symm

/-- For `n > 2`, `ζₙ` is not real. -/
private lemma zeta_not_real (n : ℕ) (hn : 2 < n) :
    (starRingEnd ℂ) (zeta n) ≠ zeta n := by
  intro h
  apply (zeta_isPrimitiveRoot n (by omega)).pow_ne_one_of_pos_of_lt two_ne_zero hn
  rw [sq, ← mul_inv_cancel₀ (zeta_ne_zero n)]
  exact congrArg (zeta n * ·) (h.symm.trans (zeta_conj n))

/-- The trace `s = ζ + ζ⁻¹` is real (fixed by conjugation). -/
private lemma trace_conj (n : ℕ) :
    (starRingEnd ℂ) (zeta n + (zeta n)⁻¹) = zeta n + (zeta n)⁻¹ := by
  have hc := zeta_conj n
  have hci : (starRingEnd ℂ) ((zeta n)⁻¹) = zeta n := by
    rw [map_inv₀, hc, inv_inv]
  rw [map_add, hc, hci, add_comm]

/-- Conjugation fixes every element of `ℚ⟮s⟯`, where `s = ζ + ζ⁻¹`. -/
private lemma conj_fix_adjoin (n : ℕ) (z : ℂ)
    (hz : z ∈ IntermediateField.adjoin ℚ ({zeta n + (zeta n)⁻¹} : Set ℂ)) :
    (starRingEnd ℂ) z = z := by
  refine IntermediateField.adjoin_induction ℚ ?_ ?_ ?_ ?_ ?_ hz
  · intro x hx
    simp only [Set.mem_singleton_iff] at hx
    rw [hx]
    exact trace_conj n
  · intro x
    exact Complex.conj_ofReal x
  · intro x y _ _ hx hy
    rw [map_add, hx, hy]
  · intro x _ hx
    rw [map_inv₀, hx]
  · intro x y _ _ hx hy
    rw [map_mul, hx, hy]

/-- For `n > 2`, `ζₙ ∉ ℚ⟮s⟯`. -/
private lemma zeta_not_mem_adjoin (n : ℕ) (hn : 2 < n) :
    zeta n ∉ IntermediateField.adjoin ℚ ({zeta n + (zeta n)⁻¹} : Set ℂ) := by
  intro hmem
  exact zeta_not_real n hn (conj_fix_adjoin n _ hmem)

/-- `ζₙ` is integral over `ℤ`. -/
private lemma zeta_isIntegral (n : ℕ) (hn : 0 < n) : IsIntegral ℤ (zeta n) :=
  (zeta_isPrimitiveRoot n hn.ne').isIntegral hn

/-- `s = ζ + ζ⁻¹` is integral over `ℤ`. -/
private lemma trace_isIntegral (n : ℕ) (hn : 0 < n) :
    IsIntegral ℤ (zeta n + (zeta n)⁻¹) :=
  (zeta_isIntegral n hn).add ((zeta_isPrimitiveRoot n hn.ne').inv.isIntegral hn)

/-- The `ℤ`-minpoly of `s` is monic. -/
private lemma psi_monic (n : ℕ) (hn : 0 < n) :
    (minpoly ℤ (zeta n + (zeta n)⁻¹)).Monic :=
  minpoly.monic (trace_isIntegral n hn)

/-- The `ℚ`-degree of `s` equals its `ℤ`-minpoly degree. -/
private lemma natDegree_psi_rat (n : ℕ) (hn : 0 < n) :
    (minpoly ℚ (zeta n + (zeta n)⁻¹)).natDegree
      = (minpoly ℤ (zeta n + (zeta n)⁻¹)).natDegree := by
  have hmap := minpoly.isIntegrallyClosed_eq_field_fractions
    (R := ℤ) (S := ℂ) (K := ℚ) (L := ℂ) (trace_isIntegral n hn)
  simp only [Algebra.algebraMap_self_apply] at hmap
  rw [hmap, (psi_monic n hn).natDegree_map]

/-- The quadratic relation `ζ² = s·ζ - 1`. -/
private lemma zeta_quad (n : ℕ) :
    (zeta n) ^ 2 = (zeta n + (zeta n)⁻¹) * zeta n - 1 := by
  have h0 := zeta_ne_zero n
  field_simp
  ring

/-- The quadratic `X² - sX + 1` over `ℚ⟮s⟯`, where `s = ζ + ζ⁻¹`. -/
private noncomputable def quadPoly (n : ℕ) :
    Polynomial (IntermediateField.adjoin ℚ ({zeta n + (zeta n)⁻¹} : Set ℂ)) :=
  Polynomial.X ^ 2 + (-(Polynomial.C ⟨zeta n + (zeta n)⁻¹,
        IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩ * Polynomial.X) + 1)

private lemma quadPoly_rest_degree (n : ℕ) :
    (-(Polynomial.C ⟨zeta n + (zeta n)⁻¹,
        IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩ *
        Polynomial.X) + 1 :
      Polynomial (IntermediateField.adjoin ℚ ({zeta n + (zeta n)⁻¹} : Set ℂ))).degree
      < 2 := by
  compute_degree
  decide

private lemma quadPoly_monic (n : ℕ) : (quadPoly n).Monic :=
  Polynomial.monic_X_pow_add (quadPoly_rest_degree n)

private lemma quadPoly_natDegree (n : ℕ) : (quadPoly n).natDegree = 2 := by
  unfold quadPoly
  apply Polynomial.natDegree_eq_of_degree_eq_some
  rw [Polynomial.degree_add_eq_left_of_degree_lt, Polynomial.degree_X_pow]
  rw [Polynomial.degree_X_pow]
  exact quadPoly_rest_degree n

private lemma quadPoly_aeval (n : ℕ) :
    Polynomial.aeval (zeta n) (quadPoly n) = 0 := by
  have hq := zeta_quad n
  have hcoe : algebraMap ↥(IntermediateField.adjoin ℚ ({zeta n + (zeta n)⁻¹} : Set ℂ)) ℂ
      ⟨zeta n + (zeta n)⁻¹, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
      = zeta n + (zeta n)⁻¹ := rfl
  unfold quadPoly
  simp only [map_add, map_neg, map_mul, map_pow, map_one, Polynomial.aeval_X,
    Polynomial.aeval_C, hcoe]
  linear_combination hq

/-- `ℚ⟮s⟯`, the base field for the quadratic step, where `s = ζ + ζ⁻¹`. -/
private noncomputable abbrev baseField (n : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ({zeta n + (zeta n)⁻¹} : Set ℂ)

/-- Adjoining `ζ` to the trace field has degree two: the quadratic relation gives the
upper bound, and conjugation rules out degree one. -/
private lemma finrank_adjoin_zeta_over_trace (n : ℕ) (hn : 2 < n) :
    Module.finrank ↥(baseField n) ↥(IntermediateField.adjoin ↥(baseField n) {zeta n}) = 2 := by
  have hi : IsIntegral ↥(baseField n) (zeta n) := (zeta_isIntegral n (by omega)).tower_top
  rw [IntermediateField.adjoin.finrank hi]
  refine le_antisymm ?_ ((minpoly.two_le_natDegree_iff hi).mpr ?_)
  · rw [← quadPoly_natDegree n]
    exact Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ (quadPoly_aeval n))
      (quadPoly_monic n).ne_zero
  · rintro ⟨c, hc⟩
    have hmem : algebraMap ↥(baseField n) ℂ c ∈ baseField n := c.property
    rw [hc] at hmem
    exact zeta_not_mem_adjoin n hn hmem

/-- `ℚ⟮s⟯ ≤ ℚ⟮ζ⟯`. -/
private lemma baseField_le (n : ℕ) :
    baseField n ≤ IntermediateField.adjoin ℚ ({zeta n} : Set ℂ) := by
  have hz := IntermediateField.mem_adjoin_simple_self ℚ (zeta n)
  exact IntermediateField.adjoin_simple_le_iff.mpr (add_mem hz (inv_mem hz))

/-- `finrank ℚ ℚ⟮ζ⟯ = φ(n)`. -/
private lemma finrank_adjoin_zeta (n : ℕ) (hn : 0 < n) :
    Module.finrank ℚ ↥(IntermediateField.adjoin ℚ ({zeta n} : Set ℂ)) = n.totient := by
  have hζ := zeta_isPrimitiveRoot n (by omega)
  have hInt : IsIntegral ℚ (zeta n) := (zeta_isIntegral n hn).tower_top
  rw [IntermediateField.adjoin.finrank hInt,
    ← Polynomial.cyclotomic_eq_minpoly_rat hζ hn,
    Polynomial.natDegree_cyclotomic]

/-- `finrank ℚ ℚ⟮s⟯ = natDegree (minpoly ℚ s)`. -/
private lemma finrank_adjoin_trace (n : ℕ) (hn : 0 < n) :
    Module.finrank ℚ ↥(baseField n)
      = (minpoly ℚ (zeta n + (zeta n)⁻¹)).natDegree :=
  IntermediateField.adjoin.finrank ((trace_isIntegral n hn).tower_top)

/-- Tower equation: `deg ℚ s * 2 = φ(n)`. -/
private lemma tower_degree_eq (n : ℕ) (hn : 2 < n) :
    (minpoly ℚ (zeta n + (zeta n)⁻¹)).natDegree * 2 = n.totient := by
  rw [← finrank_adjoin_trace n (by omega), ← finrank_adjoin_zeta_over_trace n hn,
    Module.finrank_mul_finrank]
  change Module.finrank ℚ ↥(IntermediateField.restrictScalars ℚ
    (IntermediateField.adjoin ↥(baseField n) {zeta n})) = _
  rw [IntermediateField.restrictScalars_adjoin_eq_sup, sup_eq_right.mpr (baseField_le n),
    finrank_adjoin_zeta n (by omega)]

/-- The `ℤ`-minpoly degree of `s` is `φ(n)/2`. -/
private lemma natDegree_psi_eq (n : ℕ) (hn : 2 < n) :
    (minpoly ℤ (zeta n + (zeta n)⁻¹)).natDegree = n.totient / 2 := by
  rw [← natDegree_psi_rat n (by omega), ← tower_degree_eq n hn, Nat.mul_div_cancel _ (by decide)]

/-- For `2 < n`, `n.totient` is even and the `natDegree` of the real cyclotomic
polynomial `realCyclotomicPolynomial n` equals `n.totient / 2`. The `Even`
conjunct makes the source's exact half machine-visible under natural-number
division.

Source: Pinthira Tangsupphathawat and Vichian Laohakosol, "Minimal Polynomials
of Algebraic Cosine Values at Rational Multiples of π", Journal of Integer
Sequences 19 (2016), source lines 83–90:
https://cs.uwaterloo.ca/journals/JIS/VOL19/Laohakosol/lao2.tex
source SHA-256 `15e6923301658b132cd14eb587f480152fbf9dd9554ecbc6ce321216d9314455`
normalized no-final-newline span SHA-256
`e91ccd0347f84043d402747f2c4aaf5e6d5f22cba3840369c7fb8a8732dbe039`

Proves `Wanted` entry `natDegree_realCyclotomicPolynomial`.
-/
theorem natDegree_realCyclotomicPolynomial (n : ℕ) (hn : 2 < n) :
    Even n.totient ∧ (realCyclotomicPolynomial n).natDegree = n.totient / 2 :=
  ⟨Nat.totient_even hn, natDegree_psi_eq n hn⟩

/-- The cleared polynomial `R(X) = Σₖ aₖ X^(e-k) (X²+1)^k`, where `ψ = Σₖ aₖ X^k`
is the real cyclotomic polynomial of degree `e`. -/
private noncomputable def clearPoly (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range ((minpoly ℤ (zeta n + (zeta n)⁻¹)).natDegree + 1),
    Polynomial.C ((minpoly ℤ (zeta n + (zeta n)⁻¹)).coeff k)
      * (Polynomial.X ^ ((minpoly ℤ (zeta n + (zeta n)⁻¹)).natDegree - k)
        * (Polynomial.X ^ 2 + 1) ^ k)

/-- If `x * y = 1` in a commutative ring `S` with a `ℤ`-algebra structure, then
`R(x) = x^e · ψ(x + y)`, where `ψ` is the real cyclotomic polynomial of degree `e`. -/
private lemma aeval_clearPoly {S : Type*} [CommRing S] [Algebra ℤ S] (n : ℕ) (x y : S)
    (hxy : x * y = 1) :
    Polynomial.aeval x (clearPoly n)
      = x ^ (minpoly ℤ (zeta n + (zeta n)⁻¹)).natDegree
        * Polynomial.aeval (x + y) (minpoly ℤ (zeta n + (zeta n)⁻¹)) := by
  unfold clearPoly
  set e := (minpoly ℤ (zeta n + (zeta n)⁻¹)).natDegree with he
  rw [map_sum, Polynomial.aeval_eq_sum_range, ← he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hke := Finset.mem_range_succ_iff.mp hk
  have hZ : x ^ 2 + 1 = x * (x + y) := by
    linear_combination -hxy
  have hpow : x ^ (e - k) * x ^ k = x ^ e := by
    rw [← pow_add, Nat.sub_add_cancel hke]
  simp only [map_mul, map_pow, map_add, map_one, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.smul_def]
  rw [hZ, mul_pow]
  linear_combination (algebraMap ℤ S ((minpoly ℤ (zeta n + (zeta n)⁻¹)).coeff k)
    * (x + y) ^ k) * hpow

/-- `R(ζ) = 0`. -/
private lemma clearPoly_aeval (n : ℕ) :
    Polynomial.aeval (zeta n) (clearPoly n) = 0 := by
  rw [aeval_clearPoly n (zeta n) (zeta n)⁻¹ (mul_inv_cancel₀ (zeta_ne_zero n)),
    minpoly.aeval, mul_zero]

/-- The factor `(X² + 1)^k` in the cleared polynomial has degree `2k`. -/
private lemma natDegree_clearFactor (k : ℕ) :
    ((Polynomial.X ^ 2 + 1 : Polynomial ℤ) ^ k).natDegree = 2 * k := by
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_add_one, Polynomial.natDegree_X_pow,
    mul_comm]

/-- Per-term degree bound: each summand has degree `≤ e + k`. -/
private lemma clearPoly_term_natDegree (n : ℕ) (k : ℕ)
    (hke : k ≤ (minpoly ℤ (zeta n + (zeta n)⁻¹)).natDegree) :
    (Polynomial.C ((minpoly ℤ (zeta n + (zeta n)⁻¹)).coeff k)
      * (Polynomial.X ^ ((minpoly ℤ (zeta n + (zeta n)⁻¹)).natDegree - k)
        * (Polynomial.X ^ 2 + 1) ^ k)).natDegree
    ≤ (minpoly ℤ (zeta n + (zeta n)⁻¹)).natDegree + k := by
  refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans ?_)
  rw [Polynomial.natDegree_X_pow, natDegree_clearFactor]
  omega

/-- `natDegree R ≤ 2e`. -/
private lemma clearPoly_natDegree_le (n : ℕ) :
    (clearPoly n).natDegree ≤ 2 * (minpoly ℤ (zeta n + (zeta n)⁻¹)).natDegree := by
  unfold clearPoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  have hke := Finset.mem_range_succ_iff.mp hk
  exact (clearPoly_term_natDegree n k hke).trans (by omega)

/-- The leading coefficient of `R` is `1`. -/
private lemma clearPoly_coeff (n : ℕ) (hn : 2 < n) :
    (clearPoly n).coeff (2 * (minpoly ℤ (zeta n + (zeta n)⁻¹)).natDegree) = 1 := by
  unfold clearPoly
  set e := (minpoly ℤ (zeta n + (zeta n)⁻¹)).natDegree with he
  have hae : (minpoly ℤ (zeta n + (zeta n)⁻¹)).coeff e = 1 :=
    (psi_monic n (by omega)).coeff_natDegree
  have hX2monic : (Polynomial.X ^ 2 + 1 : Polynomial ℤ).Monic :=
    Polynomial.monic_X_pow_add_C 1 two_ne_zero
  rw [Polynomial.finsetSum_coeff,
    Finset.sum_eq_single_of_mem e (Finset.mem_range_succ_iff.mpr le_rfl)]
  · rw [hae, Polynomial.C_1, Nat.sub_self, pow_zero, one_mul, one_mul, ← natDegree_clearFactor e]
    exact (hX2monic.pow e).coeff_natDegree
  · intro k hk hke
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hkle := Finset.mem_range_succ_iff.mp hk
    exact (clearPoly_term_natDegree n k hkle).trans_lt (by omega)

/-- `R` has degree `2e`. -/
private lemma clearPoly_natDegree (n : ℕ) (hn : 2 < n) :
    (clearPoly n).natDegree = 2 * (minpoly ℤ (zeta n + (zeta n)⁻¹)).natDegree :=
  Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (clearPoly_natDegree_le n)
    ((clearPoly_coeff n hn).trans_ne one_ne_zero)

private lemma clearPoly_monic (n : ℕ) (hn : 2 < n) : (clearPoly n).Monic :=
  Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ (clearPoly_natDegree_le n)
    (clearPoly_coeff n hn)

/-- `R = Φₙ`. -/
private lemma clearPoly_eq (n : ℕ) (hn : 2 < n) :
    clearPoly n = Polynomial.cyclotomic n ℤ := by
  have hζ := zeta_isPrimitiveRoot n (by omega)
  have hP : Polynomial.cyclotomic n ℤ = minpoly ℤ (zeta n) :=
    Polynomial.cyclotomic_eq_minpoly hζ (by omega)
  have hdvd : Polynomial.cyclotomic n ℤ ∣ clearPoly n := by
    rw [hP]
    apply minpoly.isIntegrallyClosed_dvd (zeta_isIntegral n (by omega))
    exact clearPoly_aeval n
  refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (Polynomial.cyclotomic.monic n ℤ) (clearPoly_monic n hn) hdvd ?_
  rw [clearPoly_natDegree n hn, Polynomial.natDegree_cyclotomic, natDegree_psi_eq n hn]
  exact Nat.mul_div_le _ _

/-- Laurent transfer: `toLaurent R = T^d · ψ(T + T⁻¹)`. -/
private lemma transfer (n : ℕ) (hn : 2 < n) :
    Polynomial.toLaurent (clearPoly n)
      = LaurentPolynomial.T (((n.totient / 2 : ℕ)) : ℤ)
        * Polynomial.aeval (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1))
          (minpoly ℤ (zeta n + (zeta n)⁻¹)) := by
  have hT : (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) * LaurentPolynomial.T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  have hL : Polynomial.toLaurent (clearPoly n)
      = Polynomial.aeval (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) (clearPoly n) := by
    have h := Polynomial.aeval_algHom_apply Polynomial.toLaurentAlg Polynomial.X (clearPoly n)
    rw [Polynomial.aeval_X_left_apply, Polynomial.toLaurentAlg_apply,
      Polynomial.toLaurentAlg_apply, Polynomial.toLaurent_X] at h
    exact h.symm
  rw [hL, aeval_clearPoly n (LaurentPolynomial.T 1) (LaurentPolynomial.T (-1)) hT,
    LaurentPolynomial.T_pow, mul_one, natDegree_psi_eq n hn]

/-- **Lehmer's identity for the real cyclotomic polynomial.** Let $n > 2$ be a natural number, let
$\psi_n$ be the real cyclotomic polynomial, let $\Phi_n \in \mathbb{Z}[X]$ be the $n$-th
cyclotomic polynomial, and let $\varphi$ be Euler's totient function. Then in the ring
$\mathbb{Z}[x, x^{-1}]$ of Laurent polynomials over $\mathbb{Z}$,
$x^{\varphi(n)/2} \, \psi_n(x + x^{-1}) = \Phi_n(x)$, that is,
$\psi_n(x + x^{-1}) = x^{-\varphi(n)/2} \, \Phi_n(x)$.

Proves `Wanted` entry `lehmer_cyclotomic_identity`.

Source: Pinthira Tangsupphathawat and Vichian Laohakosol, "Minimal Polynomials of
Algebraic Cosine Values at Rational Multiples of π", Journal of Integer Sequences 19
(2016), source lines 83-90:
https://cs.uwaterloo.ca/journals/JIS/VOL19/Laohakosol/lao2.tex
source SHA-256 15e6923301658b132cd14eb587f480152fbf9dd9554ecbc6ce321216d9314455
normalized no-final-newline span SHA-256
e91ccd0347f84043d402747f2c4aaf5e6d5f22cba3840369c7fb8a8732dbe039
-/
theorem lehmer_cyclotomic_identity (n : ℕ) (hn : 2 < n) :
    LaurentPolynomial.T (↑(n.totient / 2)) *
      Polynomial.aeval (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1))
        (realCyclotomicPolynomial n) =
      Polynomial.toLaurent (Polynomial.cyclotomic n ℤ) := by
  have hR := clearPoly_eq n hn
  have htrans := transfer n hn
  have hdef : realCyclotomicPolynomial n
      = minpoly ℤ (zeta n + (zeta n)⁻¹) := rfl
  rw [hdef, ← hR]
  exact htrans.symm

end MetaMathlibExt
