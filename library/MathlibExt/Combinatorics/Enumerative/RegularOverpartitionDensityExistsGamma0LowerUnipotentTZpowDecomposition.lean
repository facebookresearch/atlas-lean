/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Topology.Instances.Real.Lemmas
public import MathlibExt.Combinatorics.Enumerative.Partition.FiniteEulerProductCongruence
public import MathlibExt.Combinatorics.Enumerative.Partition.Overpartition
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.Modular
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Double coset representatives for `Γ₀(N)`

This module proves `exists_gamma0_lowerUnipotent_T_zpow_decomposition`: when `N` is squarefree,
or even with `N / 2` squarefree, then for every `γ` in `SL(2, ℤ)` there is exactly one divisor
`δ` of `N` for which `γ` factors as an element of `Γ₀(N)` times the lower unipotent matrix of
`δ` times an integer power of `T`.

Source: Murugan P and Fathima S. N, *Arithmetic Density of Certain ℓ-Regular Overpartitions*,
INTEGERS 25 (2025), Article A3, Lemma 3 (`integers-2025-A3-lem-3`), quoting Wang, Lemma 4.3.
-/

namespace MetaMathlibExt

open Matrix.SpecialLinearGroup
open scoped MatrixGroups

/-- The lower unipotent matrix with `δ` below the diagonal. -/
private def lowerUnipotent (δ : ℕ) : SL(2, ℤ) :=
  ⟨!![1, 0; (δ : ℤ), 1], by simp [Matrix.det_fin_two]⟩

private theorem gamma_mem_iff (N : ℕ) (γ : SL(2, ℤ)) (δ : ℕ) (h : ℤ) :
    γ * (lowerUnipotent δ * ModularGroup.T ^ h)⁻¹ ∈ CongruenceSubgroup.Gamma0 N
      ↔ (N : ℤ) ∣ γ.1 1 0 * ((δ : ℤ) * h + 1) + γ.1 1 1 * (-(δ : ℤ)) := by
  have hL : (lowerUnipotent δ).1 = !![1, 0; (δ : ℤ), 1] := rfl
  rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [hL, SL2_inv_expl, ModularGroup.coe_T_zpow, Matrix.mul_apply, add_comm, mul_comm]

private theorem N_ne_zero (N : ℕ)
    (hsq : Squarefree N ∨ (2 ∣ N ∧ Squarefree (N / 2))) : N ≠ 0 := by
  rintro rfl
  exact hsq.elim (·.ne_zero rfl) (·.2.ne_zero rfl)

private theorem gcd_eq_one_or_two (a b : ℕ)
    (hsq : Squarefree (a * b) ∨ (2 ∣ a * b ∧ Squarefree (a * b / 2))) :
    Nat.gcd a b = 1 ∨ Nat.gcd a b = 2 := by
  rcases hsq with h | ⟨⟨M, hM⟩, h⟩
  · exact .inl (Nat.coprime_of_squarefree_mul h)
  have hg := Nat.mul_dvd_mul (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
  rw [hM] at hg
  rw [hM, Nat.mul_div_cancel_left _ two_pos] at h
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' (Nat.gcd a b)
  · rw [hk] at hg ⊢
    obtain ⟨t, ht⟩ := hg
    have hkM : k * k ∣ M := ⟨2 * t, Nat.eq_of_mul_eq_mul_left two_pos (by rw [ht]; ring)⟩
    exact .inr (by rw [Nat.isUnit_iff.mp (h k hkM)])
  · have hc : Nat.Coprime (Nat.gcd a b) 2 := Nat.coprime_two_right.mpr ⟨k, hk⟩
    exact .inl (Nat.isUnit_iff.mp (h _ ((hc.mul_left hc).dvd_of_dvd_mul_left hg)))

private theorem exists_delta_h (c d : ℤ) (N : ℕ) (hcop : IsCoprime c d)
    (hsq : Squarefree N ∨ (2 ∣ N ∧ Squarefree (N / 2))) :
    ∃ δ₀ : ℕ, δ₀ ∣ N ∧ ∃ h : ℤ,
      (N : ℤ) ∣ c * ((δ₀ : ℤ) * h + 1) + d * (-(δ₀ : ℤ)) := by
  have hbez := Int.gcd_eq_gcd_ab c N
  have hg0 : (Int.gcd c N : ℤ) ≠ 0 := by
    exact_mod_cast Int.gcd_ne_zero_right (Nat.cast_ne_zero.mpr (N_ne_zero N hsq))
  obtain ⟨c', hc⟩ := Int.gcd_dvd_left c N
  obtain ⟨N', hN⟩ := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right c N)
  refine ⟨Int.gcd c N, ⟨N', hN⟩, ?_⟩
  generalize Int.gcd c N = g, Int.gcdA c N = u, Int.gcdB c N = v at *
  subst hc hN
  push_cast at hbez ⊢
  have huv : c' * u + N' * v = 1 := mul_left_cancel₀ hg0 (by linear_combination -hbez)
  have hdvd : (Nat.gcd g N' : ℤ) ∣ c' - d := by
    rcases gcd_eq_one_or_two g N' hsq with h1 | h2
    · simp [h1]
    · have h2g : (2 : ℤ) ∣ g := by exact_mod_cast h2 ▸ Nat.gcd_dvd_left g N'
      have h2N : (2 : ℤ) ∣ N' := by exact_mod_cast h2 ▸ Nat.gcd_dvd_right g N'
      have hc' : Odd c' := Int.isCoprime_two_right.mp
        (IsCoprime.of_isCoprime_of_dvd_right ⟨u, v, by linear_combination huv⟩ h2N)
      have hd : Odd d := Int.isCoprime_two_left.mp
        (hcop.of_isCoprime_of_dvd_left (h2g.mul_right c'))
      rw [h2]
      exact (hc'.sub_odd hd).two_dvd
  obtain ⟨k, hk⟩ := hdvd
  have hab := Nat.gcd_eq_gcd_ab g N'
  generalize Nat.gcdA g N' = a, Nat.gcdB g N' = b at hab
  exact ⟨-(u * a * k), (b + v * g * a) * k,
    by linear_combination g * hk - g * g * a * k * huv + g * k * hab⟩

private theorem eq_gcd_of_valid (c d : ℤ) (N : ℕ) (hcop : IsCoprime c d)
    (δ : ℕ) (hδN : δ ∣ N) (h : ℤ)
    (hdiv : (N : ℤ) ∣ c * ((δ : ℤ) * h + 1) + d * (-(δ : ℤ))) :
    δ = Nat.gcd c.natAbs N := by
  replace hdiv : (N : ℤ) ∣ c + (δ : ℤ) * (c * h - d) := by convert hdiv using 1; ring
  have hδc : (δ : ℤ) ∣ c :=
    (dvd_add_left (dvd_mul_right _ _)).mp ((Int.natCast_dvd_natCast.mpr hδN).trans hdiv)
  have hgc : ((Nat.gcd c.natAbs N : ℕ) : ℤ) ∣ c := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hgδ : ((Nat.gcd c.natAbs N : ℕ) : ℤ) ∣ (δ : ℤ) * (c * h - d) :=
    (dvd_add_right hgc).mp ((Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)).trans hdiv)
  have hcop' : IsCoprime c (c * h - d) := by
    simpa [sub_eq_neg_add] using hcop.neg_right.add_mul_left_right h
  exact Nat.dvd_antisymm (Nat.dvd_gcd (Int.natCast_dvd.mp hδc) hδN) <| Int.natCast_dvd_natCast.mp <|
    (hcop'.of_isCoprime_of_dvd_left hgc).dvd_of_dvd_mul_right hgδ

/-- **Double coset representatives for $\Gamma_0(N)$.** Let $N$ be a natural number such that
either $N$ is squarefree, or $N$ is even and $N/2$ is squarefree. Write $\Gamma_0(N)$ for the
group of matrices in $\mathrm{SL}_2(\mathbb{Z})$ whose lower left entry is divisible by $N$, and
$T = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$. Then for every
$\gamma \in \mathrm{SL}_2(\mathbb{Z})$ there is exactly one natural number $\delta$ dividing $N$
for which there exist $A \in \Gamma_0(N)$ and an integer $h$ with
$$\gamma = A \begin{pmatrix} 1 & 0 \\ \delta & 1 \end{pmatrix} T^h.$$

Equivalently, the matrices $\begin{pmatrix} 1 & 0 \\ \delta & 1 \end{pmatrix}$ with
$\delta \mid N$ form a complete set of representatives, without repetition, of the double cosets
$\Gamma_0(N) \backslash \mathrm{SL}_2(\mathbb{Z}) / \Gamma_\infty$, where $\Gamma_\infty$ is
generated by $T$; adding $-I$ to $\Gamma_\infty$ changes nothing, as $-I \in \Gamma_0(N)$.

Source: Murugan P and Fathima S. N, *Arithmetic Density of Certain ℓ-Regular Overpartitions*,
INTEGERS 25 (2025), Article A3, Lemma 3 (`integers-2025-A3-lem-3`), quoting Wang, Lemma 4.3.
"`N / 2` is squarefree" is read with `2 ∣ N`. -/
public theorem exists_gamma0_lowerUnipotent_T_zpow_decomposition (N : ℕ)
    (hsq : Squarefree N ∨ (2 ∣ N ∧ Squarefree (N / 2)))
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ∃! δ : ℕ, δ ∣ N ∧ ∃ A ∈ CongruenceSubgroup.Gamma0 N, ∃ h : ℤ,
      γ = A * ⟨!![1, 0; (δ : ℤ), 1], by simp [Matrix.det_fin_two]⟩ * ModularGroup.T ^ h := by
  have hcopγ := ModularGroup.bottom_row_coprime γ
  obtain ⟨δ₀, hδ₀N, h, hdiv⟩ := exists_delta_h _ _ _ hcopγ hsq
  have hδ₀eq : δ₀ = Nat.gcd (γ.1 1 0).natAbs N :=
    eq_gcd_of_valid _ _ _ hcopγ δ₀ hδ₀N h hdiv
  refine ⟨δ₀, ⟨hδ₀N, γ * (lowerUnipotent δ₀ * ModularGroup.T ^ h)⁻¹,
    (gamma_mem_iff N γ δ₀ h).mpr hdiv, h, ?_⟩, ?_⟩
  · exact ((mul_assoc _ _ _).trans (inv_mul_cancel_right _ _)).symm
  · rintro δ ⟨hδN, A, hA, h', hγ'⟩
    have hAeq : γ * (lowerUnipotent δ * ModularGroup.T ^ h')⁻¹ = A :=
      mul_inv_eq_of_eq_mul (hγ'.trans (mul_assoc _ _ _))
    exact (eq_gcd_of_valid _ _ _ hcopγ δ hδN h'
      ((gamma_mem_iff N γ δ h').mp (hAeq ▸ hA))).trans hδ₀eq.symm

end MetaMathlibExt
