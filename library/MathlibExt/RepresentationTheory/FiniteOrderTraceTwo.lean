/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.FiniteGroupCharpolyRootsOfUnity
public import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.CartanCyclic
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A matrix of finite order with trace `2` in characteristic zero is the identity

Two roots of unity with sum `2` in a field of characteristic zero are both `1`
(`MetaMathlibExt.eq_one_and_eq_one_of_pow_eq_one_of_add_eq_two`, through an embedding into `ℂ` of
the field they generate). Hence a `2 × 2` matrix of finite order with trace `2` over such a field is
the identity (`Matrix.eq_one_of_pow_eq_one_of_trace_eq_two`). This gives another way to finish the
argument of Deligne–Serre §8.6 that the lift is unramified at `ℓ ∤ N`, where the paper uses
Lemme 3.2.
-/

@[expose] public section

set_option autoImplicit false

open Polynomial

namespace Matrix

-- A complex root of unity has real part at most `1`, with equality only at `1`.
theorem _root_.Complex.re_le_one_of_pow_eq_one {n : ℕ} (hn : n ≠ 0) {z : ℂ} (hz : z ^ n = 1) :
    z.re ≤ 1 ∧ (z.re = 1 → z = 1) := by
  have hnorm : ‖z‖ = 1 := by
    have : ‖z‖ ^ n = 1 := by rw [← norm_pow, hz, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) hn).mp this
  refine ⟨(Complex.re_le_norm z).trans hnorm.le, fun hre => ?_⟩
  have hsq : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hnorm, one_pow]
  rw [hre, one_mul] at hsq
  have him : z.im = 0 := by nlinarith
  exact Complex.ext (by simpa using hre) (by simpa using him)

-- Two roots of unity in a field of characteristic zero with sum `2` are both `1`: embed the field
-- they generate over `ℚ` into `ℂ`, where a root of unity has real part at most `1`.
theorem _root_.MetaMathlibExt.eq_one_and_eq_one_of_pow_eq_one_of_add_eq_two {F : Type*} [Field F]
    [CharZero F] {n : ℕ} (hn : 0 < n) {α β : F} (hα : α ^ n = 1) (hβ : β ^ n = 1)
    (h : α + β = 2) :
    α = 1 ∧ β = 1 := by
  have hint : ∀ x : F, x ^ n = 1 → IsIntegral ℚ x := fun x hx =>
    ⟨X ^ n - C 1, monic_X_pow_sub_C 1 hn.ne', by simp [hx]⟩
  let E := IntermediateField.adjoin ℚ ({α, β} : Set F)
  have : Algebra.IsAlgebraic ℚ E := IntermediateField.isAlgebraic_adjoin (by
    rintro x (rfl | rfl)
    · exact hint _ hα
    · exact hint _ hβ)
  let φ : E →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let a : E := ⟨α, IntermediateField.subset_adjoin _ _ (by simp)⟩
  let b : E := ⟨β, IntermediateField.subset_adjoin _ _ (by simp)⟩
  have ha : a ^ n = 1 := Subtype.ext (by simpa [a] using hα)
  have hb : b ^ n = 1 := Subtype.ext (by simpa [b] using hβ)
  have hab : a + b = 2 := Subtype.ext (by push_cast [a, b]; exact h)
  have hφa : (φ a) ^ n = 1 := by rw [← map_pow, ha, map_one]
  have hφb : (φ b) ^ n = 1 := by rw [← map_pow, hb, map_one]
  have hsum : φ a + φ b = 2 := by rw [← map_add, hab, map_ofNat]
  obtain ⟨hra, hra1⟩ := Complex.re_le_one_of_pow_eq_one hn.ne' hφa
  obtain ⟨hrb, hrb1⟩ := Complex.re_le_one_of_pow_eq_one hn.ne' hφb
  have hre : (φ a).re + (φ b).re = 2 := by
    have := congrArg Complex.re hsum
    simpa using this
  have h1 : φ a = 1 := hra1 (by linarith)
  have h2 : φ b = 1 := hrb1 (by linarith)
  have hinj : Function.Injective φ := φ.toRingHom.injective
  refine ⟨?_, ?_⟩
  · have : a = 1 := hinj (h1.trans (map_one φ).symm)
    exact congrArg Subtype.val this
  · have : b = 1 := hinj (h2.trans (map_one φ).symm)
    exact congrArg Subtype.val this

/-- **A matrix of finite order with trace `2` in characteristic zero is the identity.** Let `F` be
a field of characteristic zero and `M` a `2 × 2` matrix over `F` with `M ^ n = 1` for some
`n ≥ 1` and `Tr M = 2`. Then `M = 1`: the eigenvalues of `M` are `n`-th roots of unity with sum
`2`, hence both `1` (as for complex roots of unity), so `(M - 1)² = 0` by the Cayley–Hamilton
theorem, and `1 = M ^ n = 1 + n (M - 1)` forces `M = 1`.

This gives another way to finish the inertia argument of Deligne–Serre's §8.6. There, the lifts
`ρ` and `ρ'` from two primes `ℓ ≠ ℓ'` have the same Frobenius polynomials at the primes
`p ∤ Nℓℓ'`, Lemme 3.2 makes them isomorphic, and so `ρ` is unramified outside `N`. Instead, once the
two lifts have the same characteristic polynomials everywhere (by the Chebotarev density theorem),
an element of inertia at a prime `ℓ ∤ N` acts trivially under `ρ'`, so its image under `ρ` has
trace `2` and finite order, and this lemma shows that it is `1`.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, §8.6, p. 526, for the context ("D'après le lemme 3.2, ceci entraîne que ρ et ρ'
sont isomorphes"; "Il en résulte que ρ est non ramifiée en dehors de N"); the matrix argument is
not from the paper. -/
theorem eq_one_of_pow_eq_one_of_trace_eq_two {F : Type*} [Field F] [CharZero F]
    {M : Matrix (Fin 2) (Fin 2) F} {n : ℕ} (hn : 0 < n) (hM : M ^ n = 1)
    (htr : M.trace = 2) : M = 1 := by
  classical
  let L := AlgebraicClosure F
  let ι := algebraMap F L
  have hML : (M.map ι) ^ n = 1 := by
    rw [← Matrix.map_pow, hM, Matrix.map_one _ ι.map_zero ι.map_one]
  have hroots : (X ^ n - 1 : L[X]).roots.card = n := by
    rw [IsAlgClosed.card_roots_eq_natDegree, ← C_1, natDegree_X_pow_sub_C]
  obtain ⟨s, hs, hchar⟩ := exists_charpoly_eq_prod_of_pow_eq_one hn hML hroots
  have hcard : Multiset.card s = 2 := by
    have := congrArg natDegree hchar
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
      natDegree_multiset_prod_of_monic _ (fun f hf => by
        obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hf
        exact monic_X_sub_C a)] at this
    simpa using this.symm
  obtain ⟨α, β, rfl⟩ := Multiset.card_eq_two.mp hcard
  have htrL : (M.map ι).trace = α + β := by
    rw [Matrix.trace_eq_neg_charpoly_coeff, hchar]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton, Fintype.card_fin]
    simp [coeff_mul_X_sub_C]
    ring
  have hdetL : (M.map ι).det = α * β := by
    rw [Matrix.det_eq_sign_charpoly_coeff, hchar]
    simp
  have h2 : α + β = 2 := by
    have : (M.map ι).trace = ι M.trace := by simp [Matrix.trace]
    rw [← htrL, this, htr, map_ofNat]
  obtain ⟨rfl, rfl⟩ :=
    MetaMathlibExt.eq_one_and_eq_one_of_pow_eq_one_of_add_eq_two hn (hs α (by simp))
      (hs β (by simp)) h2
  have hdet : M.det = 1 := by
    apply ι.injective
    have : ι M.det = (M.map ι).det := by rw [RingHom.map_det]; rfl
    rw [this, hdetL, mul_one, map_one]
  -- Cayley–Hamilton: `M² - 2M + 1 = 0`
  have hCH : (M - 1) * (M - 1) = 0 := by
    have h := Matrix.aeval_self_charpoly M
    rw [Matrix.charpoly_fin_two, htr, hdet] at h
    simp only [map_add, map_sub, map_pow, aeval_X, map_mul, map_ofNat, map_one] at h
    rw [← h]
    simp only [sub_mul, mul_sub, mul_one, one_mul, sq]
    rw [two_mul]
    abel
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hpow := GeneralLinearGroup.add_pow_succ_of_mul_self_eq_zero (1 : F) hCH k
  rw [map_one, add_sub_cancel, ← Nat.succ_eq_add_one, hM, one_pow, map_one, one_pow, mul_one,
    left_eq_add, smul_eq_zero] at hpow
  rcases hpow with h | h
  · exact absurd h (by exact_mod_cast Nat.succ_ne_zero k)
  · exact sub_eq_zero.mp h

end Matrix
