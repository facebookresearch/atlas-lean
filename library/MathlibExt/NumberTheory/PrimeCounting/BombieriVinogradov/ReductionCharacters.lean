/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.Analysis.Complex.Basic
public import MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradovDefs
import Mathlib.Tactic

/-!
# Bombieri–Vinogradov: reduction to Dirichlet characters

The residue-class error of Chebyshev's function is bounded through the orthogonality of Dirichlet
characters, and the twisted Chebyshev functions of a character, of its primitive character and of
the principal character are compared up to the prime powers dividing the modulus.

## References

* [H. Davenport, *Multiplicative Number Theory* (Chapter 28)][davenport1980multiplicative]
-/

@[expose] public section

namespace MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov

open ArithmeticFunction Finset

open Classical in
/-- **Character expansion of the residue-class error.** Let $q \ge 1$, let $a$ be coprime to $q$
and let $y$ be a natural number. Writing $\psi(y, \chi) = \sum_{n \le y} \chi(n) \Lambda(n)$ for
a Dirichlet character $\chi$ modulo $q$ and $\chi_0$ for the principal character,
$$\Bigl|\psi(y; q, a) - \frac{y}{\varphi(q)}\Bigr| \le \frac{1}{\varphi(q)}
\Bigl(|\psi(y, \chi_0) - y| + \sum_{\chi \ne \chi_0} |\psi(y, \chi)|\Bigr).$$

Source: [H. Davenport, *Multiplicative Number Theory*
(Chapter 28)][davenport1980multiplicative]. -/
theorem residueError_le {q : ℕ} [NeZero q] {a : ℕ} (ha : a.Coprime q) (y : ℕ) :
    MetaMathlibExt.NumberTheory.PrimeCounting.bombieriVinogradovResidueError y q a ≤
      ((q.totient : ℝ))⁻¹ *
        (‖(∑ n ∈ Ioc 0 y, (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) - (y : ℂ)‖ +
          ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
            ‖∑ n ∈ Ioc 0 y, χ n * (Λ n : ℂ)‖) := by
  classical
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  set ψ : DirichletCharacter ℂ q → ℂ := fun χ => ∑ n ∈ Ioc 0 y, χ n * (Λ n : ℂ) with hψ
  have hpsi : ((Chebyshev.psiResidueClass (a : ZMod q) (y : ℝ) : ℝ) : ℂ) =
      ((q.totient : ℂ))⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * ψ χ := by
    simp only [Chebyshev.psiResidueClass, Nat.floor_natCast, Complex.ofReal_sum, hψ, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ArithmeticFunction.vonMangoldt.residueClass_apply hu, Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    ring
  have hsplit : ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * ψ χ =
      ψ 1 + ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
        χ (a : ZMod q)⁻¹ * ψ χ := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun χ : DirichletCharacter ℂ q => χ = 1)]
    rw [Finset.filter_eq' univ (1 : DirichletCharacter ℂ q)]
    have hu' : IsUnit ((a : ZMod q)⁻¹) := by
      rw [← hu.unit_spec, ZMod.inv_coe_unit]; exact Units.isUnit _
    simp [MulChar.one_apply hu']
  have hE : (MetaMathlibExt.NumberTheory.PrimeCounting.bombieriVinogradovResidueError y q a : ℝ) =
      ‖((q.totient : ℂ))⁻¹ * ((ψ 1 - y) +
        ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
        χ (a : ZMod q)⁻¹ * ψ χ)‖ := by
    rw [MetaMathlibExt.NumberTheory.PrimeCounting.bombieriVinogradovResidueError,
      ← Real.norm_eq_abs, ← Complex.norm_real]
    congr 1
    push_cast
    rw [hpsi, hsplit]
    field_simp
    ring
  rw [hE, norm_mul, norm_inv, Complex.norm_natCast]
  gcongr
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one _ _)

private theorem sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α)
    (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) : ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    calc ∑ a ∈ t i ∪ s.biUnion t, f a ≤ ∑ a ∈ t i ∪ s.biUnion t, f a +
          ∑ a ∈ t i ∩ s.biUnion t, f a := le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => hf a)
      _ = ∑ a ∈ t i, f a + ∑ a ∈ s.biUnion t, f a := Finset.sum_union_inter
      _ ≤ _ := by gcongr

/-- **Prime powers sharing a factor with the modulus.** For natural numbers $q \ne 0$ and $y$,
the sum of $\Lambda(n)$ over $1 \le n \le y$ with $\gcd(n, q) > 1$ is at most $q \log y$ (each
prime $p \mid q$ contributes $\sum_{p^k \le y} \log p \le \log y$).

Source: [H. Davenport, *Multiplicative Number Theory*
(Chapter 28)][davenport1980multiplicative]. -/
theorem sum_vonMangoldt_not_coprime_le {q : ℕ} (hq0 : q ≠ 0) (y : ℕ) :
    ∑ n ∈ (Ioc 0 y).filter (fun n => ¬ n.Coprime q), Λ n ≤ q * Real.log y := by
  classical
  set P := q.primeFactors
  set D : ℕ → Finset ℕ := fun p => (p ^ Nat.log p y).divisors
  have hsub : ((Ioc 0 y).filter (fun n => ¬ n.Coprime q)).filter (fun n => Λ n ≠ 0) ⊆
      P.biUnion D := by
    intro n hn
    simp only [mem_filter, mem_Ioc] at hn
    obtain ⟨⟨⟨hn0, hny⟩, hnc⟩, hΛ⟩ := hn
    have hpp : IsPrimePow n := vonMangoldt_ne_zero_iff.mp hΛ
    obtain ⟨p, k, hp, hk, rfl⟩ := hpp
    have hp' : p.Prime := hp.nat_prime
    have hpq : p ∣ q := by
      by_contra h
      apply hnc
      exact Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp').mpr h)
    simp only [mem_biUnion]
    refine ⟨p, Nat.mem_primeFactors.mpr ⟨hp', hpq, hq0⟩, ?_⟩
    simp only [D, Nat.mem_divisors]
    refine ⟨Nat.pow_dvd_pow p ?_, pow_ne_zero _ hp'.ne_zero⟩
    exact Nat.le_log_of_pow_le hp'.one_lt hny
  calc ∑ n ∈ (Ioc 0 y).filter (fun n => ¬ n.Coprime q), Λ n
      = ∑ n ∈ ((Ioc 0 y).filter (fun n => ¬ n.Coprime q)).filter (fun n => Λ n ≠ 0), Λ n := by
        rw [Finset.sum_filter_ne_zero]
    _ ≤ ∑ n ∈ P.biUnion D, Λ n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => vonMangoldt_nonneg
    _ ≤ ∑ p ∈ P, ∑ n ∈ D p, Λ n := sum_biUnion_le_of_nonneg _ _ _ fun _ => vonMangoldt_nonneg
    _ ≤ ∑ p ∈ P, Real.log y := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
        simp only [D]
        rw [vonMangoldt_sum]
        rcases Nat.eq_zero_or_pos y with rfl | hy
        · simp
        · push_cast
          apply Real.log_le_log (by positivity [hp'.pos])
          exact_mod_cast Nat.pow_log_le_self p hy.ne'
    _ = P.card * Real.log y := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ q * Real.log y := by
        rcases Nat.eq_zero_or_pos y with rfl | hy
        · simp
        · have hP : P.card ≤ q := by
            refine (Finset.card_le_card fun p hp => ?_).trans (Nat.card_divisors_le_self q)
            exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hp, hq0⟩
          have hl : 0 ≤ Real.log y := Real.log_nonneg (by exact_mod_cast hy)
          gcongr

private theorem norm_sum_sub_le_of_coprime (q y : ℕ) (f g : ℕ → ℂ)
    (hfg : ∀ n, n.Coprime q → f n = g n) (h1 : ∀ n, ¬ n.Coprime q → ‖f n - g n‖ ≤ 1) :
    ‖∑ n ∈ Ioc 0 y, f n * (Λ n : ℂ) - ∑ n ∈ Ioc 0 y, g n * (Λ n : ℂ)‖ ≤
      ∑ n ∈ (Ioc 0 y).filter (fun n => ¬ n.Coprime q), Λ n := by
  classical
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
  split_ifs with h
  · simp [hfg n h]
  · exact mul_le_of_le_one_left vonMangoldt_nonneg (h1 n h)

/-- **Passing to the inducing primitive character.** For a Dirichlet character $\chi$ modulo $q$
with primitive character $\chi^*$ and a natural number $y$,
$|\psi(y, \chi) - \psi(y, \chi^*)|$ is at most the sum of $\Lambda(n)$ over $1 \le n \le y$ with
$\gcd(n, q) > 1$.

Source: [H. Davenport, *Multiplicative Number Theory*
(Chapter 28)][davenport1980multiplicative]. -/
theorem norm_psi_sub_primitive_le {q : ℕ} (χ : DirichletCharacter ℂ q) (y : ℕ) :
    ‖∑ n ∈ Ioc 0 y, χ n * (Λ n : ℂ) - ∑ n ∈ Ioc 0 y, χ.primitiveCharacter n * (Λ n : ℂ)‖ ≤
      ∑ n ∈ (Ioc 0 y).filter (fun n => ¬ n.Coprime q), Λ n := by
  refine norm_sum_sub_le_of_coprime q y _ _ (fun n hn => ?_) (fun n hn => ?_)
  · have h := χ.primitiveCharacter_apply_of_isCoprime (a := (n : ℤ))
      (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_natCast_natCast] using hn))
    simpa using h.symm
  · have hχ : χ n = 0 := by
      apply MulChar.map_nonunit
      rwa [ZMod.isUnit_iff_coprime]
    rw [hχ, zero_sub, norm_neg]
    exact DirichletCharacter.norm_le_one _ _

/-- **The principal character and Chebyshev's function.** For natural numbers $q$ and $y$, with
$\chi_0$ the principal character modulo $q$, $|\psi(y, \chi_0) - \psi(y)|$ is at most the sum of
$\Lambda(n)$ over $1 \le n \le y$ with $\gcd(n, q) > 1$.

Source: [H. Davenport, *Multiplicative Number Theory*
(Chapter 28)][davenport1980multiplicative]. -/
theorem norm_psi_one_sub_le (q y : ℕ) :
    ‖∑ n ∈ Ioc 0 y, (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ) -
        ∑ n ∈ Ioc 0 y, (1 : ℂ) * (Λ n : ℂ)‖ ≤
      ∑ n ∈ (Ioc 0 y).filter (fun n => ¬ n.Coprime q), Λ n := by
  refine norm_sum_sub_le_of_coprime q y _ _ (fun n hn => ?_) (fun n hn => ?_)
  · exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr hn)
  · rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]
    simp

end MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov
