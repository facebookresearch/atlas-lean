/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import MathlibExt.NumberTheory.SchinzelZassenhaus.Dimitrov

/-!
# Integer matrices without large eigenvalues

An integer matrix `A` of size `n` has a complex eigenvalue `μ` with `2 ≤ ‖μ‖ ^ (4 * n)`, or
`(A * (A ^ (2 * n)! - 1)) ^ n = 0`.

## Main results

* `Matrix.exists_two_le_norm_pow_or_mul_pow_sub_one_pow_eq_zero`: the statement above.
-/

open Polynomial
open scoped Nat

namespace Polynomial

-- A positive integer whose totient is at most `n` divides `(2 * n)!`.
private theorem dvd_factorial_of_totient_le {m n : ℕ} (hm : 0 < m) (h : m.totient ≤ n) :
    m ∣ (2 * n)! := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun p k hp hk => ?_
  rcases k with _ | j
  · simp
  refine Nat.dvd_factorial (pow_pos hp.pos _) ?_
  have h1 : (p ^ (j + 1)).totient ≤ n :=
    (Nat.le_of_dvd (Nat.totient_pos.mpr hm) (Nat.totient_dvd_of_dvd hk)).trans h
  rw [Nat.totient_prime_pow_succ hp] at h1
  have h2 := hp.two_le
  calc p ^ (j + 1) = p ^ j * p := pow_succ p j
    _ ≤ p ^ j * (2 * (p - 1)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * (p ^ j * (p - 1)) := by ring
    _ ≤ 2 * n := Nat.mul_le_mul_left 2 h1

-- If all roots of a monic integer polynomial are small, then its nonzero roots have finite order.
private theorem isOfFinOrder_of_forall_norm_pow_lt {p : ℤ[X]} (hp : p.Monic)
    (h : ∀ z ∈ p.aroots ℂ, ‖z‖ ^ (4 * p.natDegree) < 2) {z : ℂ} (hz : z ∈ p.aroots ℂ)
    (hz0 : z ≠ 0) : IsOfFinOrder z := by
  classical
  have hint : IsIntegral ℤ z := ⟨p, hp, (mem_aroots.mp hz).2⟩
  let K := IntermediateField.adjoin ℚ {z}
  have : NumberField K :=
    { to_charZero := inferInstance
      to_finiteDimensional := IntermediateField.adjoin.finiteDimensional hint.tower_top }
  let α : K := ⟨z, IntermediateField.mem_adjoin_simple_self ℚ z⟩
  -- the conjugates of `z` are roots of `p`
  have hconj : ∀ σ : K →+* ℂ, σ α ∈ p.aroots ℂ := by
    intro σ
    have h1 : aeval α p = 0 := by
      apply (algebraMap K ℂ).injective
      rw [map_zero, ← aeval_algebraMap_apply]
      exact (mem_aroots.mp hz).2
    refine mem_aroots.mpr ⟨hp.ne_zero, ?_⟩
    have h2 := aeval_algHom_apply σ.toIntAlgHom α p
    rw [h1, map_zero] at h2
    exact h2
  by_contra hfin
  have hα : ¬ IsOfFinOrder α := by
    rw [isOfFinOrder_iff_pow_eq_one] at hfin ⊢
    rintro ⟨m, hm, h1⟩
    exact hfin ⟨m, hm, congrArg (algebraMap K ℂ) h1⟩
  have key := MathlibExt.NumberTheory.SchinzelZassenhausWanted.NumberTheory.dimitrov α
    (IntermediateField.coe_isIntegral_iff.mp hint) (fun h0 => hz0 (congrArg (algebraMap K ℂ) h0)) hα
  set S := Finset.univ.image fun σ : K →+* ℂ => (σ α).arg
  obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun σ : K →+* ℂ => ‖σ α‖₊
  rw [NumberField.house_eq_sup', hσ, coe_nnNorm] at key
  have hS0 : S.card ≠ 0 :=
    Finset.card_ne_zero.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ σ)⟩
  have hSn : S.card ≤ p.natDegree := by
    have h1 : S ⊆ (p.aroots ℂ).toFinset.image Complex.arg := by
      intro θ hθ
      obtain ⟨τ, -, rfl⟩ := Finset.mem_image.mp hθ
      exact Finset.mem_image_of_mem _ (Multiset.mem_toFinset.mpr (hconj τ))
    exact (Finset.card_le_card h1).trans <| Finset.card_image_le.trans <|
      (Multiset.toFinset_card_le _).trans <| (card_roots' _).trans natDegree_map_le
  have h1 : 1 ≤ ‖σ α‖ := (Real.one_le_rpow one_le_two (by positivity)).trans key
  have h2 : 2 ≤ ‖σ α‖ ^ (4 * S.card) := by
    calc (2 : ℝ) = ((2 : ℝ) ^ (1 / (4 * S.card) : ℝ)) ^ (4 * S.card) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
          push_cast
          rw [one_div_mul_cancel (by positivity), Real.rpow_one]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) key _
  exact (h _ (hconj σ)).not_ge (h2.trans (pow_le_pow_right₀ h1 (Nat.mul_le_mul_left 4 hSn)))

-- Kronecker's theorem with explicit constants.
private theorem exists_two_le_norm_pow_or_forall_pow_eq_one {p : ℤ[X]} (hp : p.Monic) :
    (∃ z ∈ p.aroots ℂ, 2 ≤ ‖z‖ ^ (4 * p.natDegree)) ∨
      ∀ z ∈ p.aroots ℂ, z ≠ 0 → z ^ (2 * p.natDegree)! = 1 := by
  rw [or_iff_not_imp_left]
  intro h z hz hz0
  have hfin := isOfFinOrder_of_forall_norm_pow_lt hp
    (fun w hw => not_le.mp fun h1 => h ⟨w, hw, h1⟩) hz hz0
  have hroot := (mem_aroots.mp hz).2
  refine orderOf_dvd_iff_pow_eq_one.mp
    (dvd_factorial_of_totient_le (orderOf_pos_iff.mpr hfin) ?_)
  exact (IsPrimitiveRoot.orderOf z).totient_le_degree_minpoly.trans
    (natDegree_le_of_dvd (minpoly.isIntegrallyClosed_dvd ⟨p, hp, hroot⟩ hroot) hp.ne_zero)

end Polynomial

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Integer matrices without large eigenvalues.** Let $A$ be a square matrix of size $n$ with
integer entries, let $I$ be the identity matrix, and put $Q = (2n)!$. Then $A$ has a complex
eigenvalue $\mu$ with $|\mu|^{4n} \ge 2$, or $(A (A^Q - I))^n = 0$.

Source: V. Dimitrov, *A proof of the Schinzel–Zassenhaus conjecture on polynomials*,
arXiv:1912.12545, Theorem 1, for the bound $|\mu|^{4n} \ge 2$; L. Kronecker, *Zwei Sätze über
Gleichungen mit ganzzahligen Coefficienten*, Journal für die reine und angewandte Mathematik 53
(1857), 173–175, for algebraic integers whose conjugates all lie in the closed unit disc.
Formalized here. -/
public theorem exists_two_le_norm_pow_or_mul_pow_sub_one_pow_eq_zero (A : Matrix ι ι ℤ) :
    (∃ μ ∈ spectrum ℂ (A.map (Int.castRingHom ℂ)), 2 ≤ ‖μ‖ ^ (4 * Fintype.card ι)) ∨
      (A * (A ^ (2 * Fintype.card ι)! - 1)) ^ Fintype.card ι = 0 := by
  have hmem : ∀ z, z ∈ A.charpoly.aroots ℂ → z ∈ spectrum ℂ (A.map (Int.castRingHom ℂ)) := by
    intro z hz
    rw [mem_spectrum_iff_isRoot_charpoly, charpoly_map]
    exact isRoot_of_mem_roots hz
  have hA := exists_two_le_norm_pow_or_forall_pow_eq_one A.charpoly_monic
  rw [charpoly_natDegree_eq_dim] at hA
  refine hA.imp (fun ⟨z, hz, h⟩ => ⟨z, hmem z hz, h⟩) fun h => ?_
  set Q := (2 * Fintype.card ι)!
  have hdvd : A.charpoly ∣ (X * (X ^ Q - 1)) ^ Fintype.card ι := by
    rw [← map_dvd_map (algebraMap ℤ ℂ) Int.cast_injective A.charpoly_monic]
    have hs := IsAlgClosed.splits (A.charpoly.map (algebraMap ℤ ℂ))
    have h1 := Multiset.prod_dvd_prod_of_dvd (S := A.charpoly.aroots ℂ) (fun z => X - C z)
      (fun _ => (X * (X ^ Q - 1) : ℤ[X]).map (algebraMap ℤ ℂ)) fun z hz => by
        rw [dvd_iff_isRoot]
        by_cases hz0 : z = 0
        · simp [hz0]
        · simp [h z hz hz0]
    rwa [← hs.eq_prod_roots_of_monic (A.charpoly_monic.map _), Multiset.map_const',
      Multiset.prod_replicate, ← hs.natDegree_eq_card_roots, A.charpoly_monic.natDegree_map,
      charpoly_natDegree_eq_dim, ← Polynomial.map_pow] at h1
  obtain ⟨q, hq⟩ := hdvd
  have h1 := congrArg (aeval A) hq
  rwa [map_mul (aeval A) A.charpoly, aeval_self_charpoly, zero_mul, map_pow, map_mul, map_sub,
    map_pow, aeval_X, map_one] at h1

end Matrix
