/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith

/-!
# Weak rigidity of Ulam sequences

This file proves the interval-cover statement of the weak rigidity theorem.
It uses singleton intervals with negative slopes to encode individual parameter values.

Source: Joshua Hinman, Borys Kuca, Alexander Schlesinger, and Arseniy Sheydvasser,
*The unreasonable rigidity of Ulam sequences*, arXiv:1711.00145, Theorem 1.1.
-/

@[expose] public section

namespace MetaMathlibExt

section Helpers

private def candidates (u : ℕ → ℕ) (t : ℕ) : Set ℕ :=
  {m | u (t - 1) < m ∧ ∃! ij : Fin t × Fin t,
    (ij.1 : ℕ) < (ij.2 : ℕ) ∧ u ij.1 + u ij.2 = m}

private def IsUlam (n : ℕ) (u : ℕ → ℕ) : Prop :=
  u 0 = 1 ∧ u 1 = n ∧ StrictMono u ∧
    ∀ t : ℕ, 2 ≤ t → IsLeast (candidates u t) (u t)

private theorem ulam_unique {n : ℕ} {u v : ℕ → ℕ} (hu : IsUlam n u) (hv : IsUlam n v) :
    u = v := by
  funext t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases ht : 2 ≤ t
    · have he : candidates u t = candidates v t := by
        ext m
        simp only [candidates, Set.mem_ofPred_eq, ih (t - 1) (by omega), ih _ (Fin.isLt _)]
      have hu' := hu.2.2.2 t ht
      rw [he] at hu'
      exact hu'.unique (hv.2.2.2 t ht)
    · have h : t = 0 ∨ t = 1 := by omega
      rcases h with rfl | rfl
      · exact hu.1.trans hv.1.symm
      · exact hu.2.1.trans hv.2.1.symm

private def encodedMember (p : ℕ × ℕ) : Prop :=
  ∃ u, IsUlam p.1 u ∧ p.2 ∈ Set.range u

private def descent (p : ℕ × ℕ) : ℤ :=
  (p.1 : ℤ) * p.1 + p.2 + 1

private theorem decode_value {p : ℕ × ℕ} {n x : ℕ} (hx : 1 ≤ x)
    (hbound : (x : ℤ) ≤ (n : ℤ) * n)
    (he : (x : ℤ) = -(descent p) * n + (p.2 + descent p * p.1)) :
    p = (n, x) := by
  have hx₀ : (1 : ℤ) ≤ x := by exact_mod_cast hx
  have hsquare : 0 ≤ (p.1 : ℤ) * p.1 := mul_self_nonneg _
  have hp₂ : 0 ≤ (p.2 : ℤ) := Int.natCast_nonneg _
  have hd : 0 ≤ descent p := by
    unfold descent
    omega
  have hn : p.1 = n := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmul := mul_nonneg hd (show 0 ≤ (n : ℤ) - p.1 - 1 by omega)
      unfold descent at he hmul
      nlinarith only [he, hmul, hsquare, hx₀]
    · have hmul := mul_nonneg hd (show 0 ≤ (p.1 : ℤ) - n - 1 by omega)
      have hle : (n : ℤ) * n ≤ (p.1 : ℤ) * p.1 :=
        mul_self_le_mul_self (Int.natCast_nonneg _) (by omega)
      unfold descent at he hmul
      nlinarith only [he, hmul, hp₂, hle, hbound]
  have hx' : p.2 = x := by
    rw [hn] at he
    have heq : (x : ℤ) = (p.2 : ℤ) := by linarith only [he]
    omega
  exact Prod.ext hn hx'

end Helpers

/-- **Hinman–Kuca–Schlesinger–Sheydvasser weak rigidity theorem for Ulam sequences.** There
exist sequences of integers $(a_k)$, $(b_k)$, $(c_k)$, $(d_k)$ indexed by $k \in \mathbb{N}$ with
the following property. For every real $C > 0$ there is a natural number $N > 0$ such that for
every natural number $n \ge N$ with $n > 1$, and every sequence of natural numbers
$u_0, u_1, u_2, \dots$ with $u_0 = 1$ and $u_1 = n$ that is strictly increasing and in which, for
every $t \ge 2$, $u_t$ is the least natural number $m > u_{t-1}$ for which there is exactly one
pair of indices $(i, j)$ with $i < j < t$ and $u_i + u_j = m$, the following holds: for every
natural number $x$ with $1 \le x \le Cn$, $x$ is a term of the sequence $u$ if and only if
$a_k n + b_k \le x \le c_k n + d_k$ for some $k \in \mathbb{N}$.

Source: Weak Rigidity Theorem, Theorem 1.1 of HKSS_2019_1, as stated in Sheydvasser, JIS VOL24,
lines 150-155.

Source identifiers (stable):
- canonical_name: Hinman-Kuca-Schlesinger-Sheydvasser weak rigidity theorem for Ulam sequences
- concept_id: jis_dep_b6bd02b67460015658284d14
- grounded_candidate_id: jis_grounded_4a3f4c32b68e2308906fe08d
- source_url: https://cs.uwaterloo.ca/journals/JIS/VOL24/Sheydvasser/sheyd3.tex
- source lines: 150-155
- source_sha256: ee0e4d944870bbfc4ebf49a21dc3a129f9857c6c19b0fffc73a7c923d4baed68
- source_text_sha256: 03e5dd3a6e1e0d117dd2ca2e2724758fc7ee26ac232c48855b404c8ff267e4fe
- label: Weak Rigidity Theorem; cite: Theorem 1.1 of HKSS_2019_1
- corrected mentions/papers/proof-uses: 6/1/1
-/
public theorem hinman_kuca_schlesinger_sheydvasser_weak_rigidity : ∃ a b c d : ℕ → ℤ, ∀ C : ℝ, 0 <
  C → ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → 1 < n → ∀ u : ℕ → ℕ, u 0 = 1 → u 1 = n → StrictMono u →
  (∀ t : ℕ, 2 ≤ t → IsLeast
  {m : ℕ | u (t - 1) < m ∧ ∃! ij : Fin t × Fin t, (ij.1 : ℕ) < (ij.2 : ℕ) ∧ u ij.1 + u ij.2 = m}
  (u t)) → ∀ x : ℕ, 1 ≤ x → (x : ℝ) ≤ C * n →
  (x ∈ Set.range u ↔ ∃ i : ℕ, a i * (n : ℤ) + b i ≤ (x : ℤ) ∧ (x : ℤ) ≤ c i * (n : ℤ) + d i)
    := by
  classical
  -- At index (m, y), the singleton equals y at n = m and drops below 1 at n > m.
  -- At n < m it lies strictly above n². An unused index gives the singleton {0}.
  let a : ℕ → ℤ := fun i => if encodedMember (Nat.unpair i) then -descent (Nat.unpair i) else 0
  let b : ℕ → ℤ := fun i =>
    if encodedMember (Nat.unpair i) then
      (Nat.unpair i).2 + descent (Nat.unpair i) * (Nat.unpair i).1
    else 0
  refine ⟨a, b, a, b, ?_⟩
  intro C hC
  obtain ⟨N, hN⟩ := exists_nat_gt C
  refine ⟨N, ?_, ?_⟩
  · exact_mod_cast (hC.trans hN)
  intro n hn hn₁ u h₀ h₁ hmono hgreedy x hx hCx
  have hu : IsUlam n u := ⟨h₀, h₁, hmono, hgreedy⟩
  have hCn : C ≤ (n : ℝ) := hN.le.trans (by exact_mod_cast hn)
  have hn₀ : (0 : ℝ) ≤ n := by exact_mod_cast (Nat.zero_lt_one.trans hn₁).le
  have hbound : (x : ℤ) ≤ (n : ℤ) * n := by
    exact_mod_cast (hCx.trans (mul_le_mul_of_nonneg_right hCn hn₀))
  constructor
  · intro hmem
    have hp : encodedMember (n, x) := ⟨u, hu, hmem⟩
    refine ⟨Nat.pair n x, ?_⟩
    simp only [a, b, Nat.unpair_pair, ite_eq_left hp]
    have he : -descent (n, x) * (n : ℤ) + (x + descent (n, x) * n) = x := by
      ring
    rw [he]
    exact ⟨le_rfl, le_rfl⟩
  · rintro ⟨i, hlo, hhi⟩
    have he := le_antisymm hhi hlo
    by_cases hp : encodedMember (Nat.unpair i)
    · simp only [a, b, ite_eq_left hp] at he
      have hpair := decode_value hx hbound he
      rw [hpair] at hp
      obtain ⟨v, hv, hmem⟩ := hp
      rwa [ulam_unique hv hu] at hmem
    · simp only [a, b, ite_eq_right hp, zero_mul, add_zero] at he
      omega

end MetaMathlibExt
