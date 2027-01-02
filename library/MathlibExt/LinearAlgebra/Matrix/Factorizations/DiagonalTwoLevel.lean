/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.Factorizations.TwoLevel

/-!
# Diagonal unitaries as products on disjoint pairs

Barenco et al., *Elementary gates for quantum computation*, §8, p. 27
([arXiv:quant-ph/9503016](https://arxiv.org/abs/quant-ph/9503016)), factor the diagonal phase
matrix in dimension `2 ^ n` into `2 ^ (n - 1)` two-level matrices. Pairing consecutive
coordinates gives the same construction in any even dimension. The product is an equality of
matrices, not equality up to global phase. Identity factors count as factors.
-/

@[expose] public section

namespace Matrix

/-- Keep the entries of `u` at coordinates `2t` and `2t + 1` that lie in `Fin d`, and put `1`
elsewhere on the diagonal. -/
def diagonalPairFactor {d : ℕ} (u : Fin d → ℂ) (t : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  diagonal fun i => if i.val / 2 = t then u i else 1

/-- At `i : Fin d`, the diagonal entry of factor `t` is `u i` if `i.val` is `2 * t` or
`2 * t + 1`, and `1` otherwise. -/
lemma diagonalPairFactor_apply_diag {d : ℕ} (u : Fin d → ℂ) (t : ℕ) (i : Fin d) :
    diagonalPairFactor u t i i = if i.val = 2 * t ∨ i.val = 2 * t + 1 then u i else 1 := by
  simp only [diagonalPairFactor, diagonal_apply_eq]
  simp only [show i.val / 2 = t ↔ i.val = 2 * t ∨ i.val = 2 * t + 1 by omega]

/-- Unit-modulus entries make each pair factor unitary. No determinant condition is assumed. -/
lemma diagonalPairFactor_mem_unitaryGroup {d : ℕ} {u : Fin d → ℂ} (hu : ∀ i, ‖u i‖ = 1)
    (t : ℕ) : diagonalPairFactor u t ∈ unitaryGroup (Fin d) ℂ := by
  apply diagonal_mem_unitary.mpr
  apply Pi.mem_unitary_iff.mpr
  intro i
  change (if i.val / 2 = t then u i else 1) ∈ unitary ℂ
  split
  · have h : star (u i) * u i = 1 := by simpa [hu i] using RCLike.conj_mul (u i)
    exact ⟨h, mul_comm (u i) _ ▸ h⟩
  · exact one_mem _

/-- A complete pair gives a two-level matrix at the specified distinct indices, even if both
selected entries are `1`. -/
lemma diagonalPairFactor_isTwoLevel {d : ℕ} (u : Fin d → ℂ) {t : ℕ} (ht : 2 * t + 1 < d) :
    (diagonalPairFactor u t).IsTwoLevel ⟨2 * t, by omega⟩ ⟨2 * t + 1, ht⟩ := by
  refine ⟨fun h => by simpa using congrArg Fin.val h, fun i j hout => ?_⟩
  by_cases h : i = j
  · subst j
    have hne := hout.elim id id
    simp only [ne_eq, Fin.ext_iff] at hne
    simp [diagonalPairFactor_apply_diag, hne.1, hne.2]
  · rw [diagonalPairFactor, diagonal_apply_ne _ h, one_apply_ne h]

/-- Distinct slots in dimension `2 * k` have disjoint designated coordinate pairs. -/
lemma diagonalPairFactor_disjoint {k : ℕ} {s t : Fin k} (hst : s ≠ t) :
    Disjoint ({⟨2 * s.val, by omega⟩, ⟨2 * s.val + 1, by omega⟩} : Finset (Fin (2 * k)))
      {⟨2 * t.val, by omega⟩, ⟨2 * t.val + 1, by omega⟩} := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hi hj
  exact hst (Fin.ext (by omega))

/-- The sets of diagonal coordinates actually changed from `1` by distinct factors are disjoint. -/
lemma diagonalPairFactor_disjoint_mulSupport {d : ℕ} (u : Fin d → ℂ) {s t : ℕ} (hst : s ≠ t) :
    Disjoint (Function.mulSupport fun i => diagonalPairFactor u s i i)
      (Function.mulSupport fun i => diagonalPairFactor u t i i) := by
  apply Set.disjoint_left.mpr
  intro i hs ht
  change diagonalPairFactor u s i i ≠ 1 at hs
  change diagonalPairFactor u t i i ≠ 1 at ht
  by_cases h : i.val / 2 = s
  · exact ht (by simp [diagonalPairFactor, h, hst])
  · exact hs (by simp [diagonalPairFactor, h])

/-- Pair factors commute as matrices. -/
lemma diagonalPairFactor_commute {d : ℕ} (u : Fin d → ℂ) (s t : ℕ) :
    Commute (diagonalPairFactor u s) (diagonalPairFactor u t) := by
  simp only [Commute, SemiconjBy, diagonalPairFactor, diagonal_mul_diagonal, mul_comm]

/-- Multiplying the `k` pair factors in order reconstructs the diagonal in dimension `2 * k`,
including the empty product for `k = 0`. No norm hypothesis is needed for this identity. -/
theorem prod_diagonalPairFactor {k : ℕ} (u : Fin (2 * k) → ℂ) :
    (List.ofFn fun t : Fin k => diagonalPairFactor u t.val).prod = diagonal u := by
  let a (t : Fin k) (i : Fin (2 * k)) : ℂ := if i.val / 2 = t.val then u i else 1
  let D := diagonalRingHom (Fin (2 * k)) ℂ
  change (List.ofFn (D ∘ a)).prod = D u
  rw [← List.map_ofFn, ← map_list_prod, Fin.prod_ofFn]
  apply congrArg D
  funext i
  let q : Fin k := ⟨i.val / 2, by omega⟩
  rw [Finset.prod_apply, Finset.prod_eq_single q]
  · simp [a, q]
  · intro t _ ht
    exact ite_eq_right (fun h => ht (Fin.ext h.symm))
  · simp

/-- In even dimension `2 * k`, the ordered list of pair factors of a unit-modulus diagonal
has exactly `k` entries. Each entry is unitary and two-level on its prescribed pair, the
entries commute, and their product is the original diagonal, with all its phases. -/
theorem diagonal_twoLevel_factorization {k : ℕ} (u : Fin (2 * k) → ℂ) (hu : ∀ i, ‖u i‖ = 1) :
    let F := fun t : Fin k => diagonalPairFactor u t.val
    (List.ofFn F).length = k ∧
      (∀ t, F t ∈ unitaryGroup (Fin (2 * k)) ℂ ∧
        (F t).IsTwoLevel ⟨2 * t.val, by omega⟩ ⟨2 * t.val + 1, by omega⟩) ∧
      (∀ s t, Commute (F s) (F t)) ∧ (List.ofFn F).prod = diagonal u :=
  ⟨List.length_ofFn, fun t => ⟨diagonalPairFactor_mem_unitaryGroup hu t.val,
    diagonalPairFactor_isTwoLevel u (by omega)⟩,
    fun s t => diagonalPairFactor_commute u s.val t.val, prod_diagonalPairFactor u⟩

private lemma two_pow_eq_twice_pred {n : ℕ} (hn : 1 ≤ n) : 2 ^ n = 2 * 2 ^ (n - 1) := by
  cases n with
  | zero => omega
  | succ n => exact Nat.pow_succ'

/-- In the `2 ^ n`-dimensional case of Barenco et al. (`n ≥ 1`), a diagonal unitary is the
ordered product of exactly `2 ^ (n - 1)` commuting unitary factors on consecutive pairs. -/
theorem diagonal_twoLevel_factorization_two_pow {n : ℕ} (hn : 1 ≤ n) (u : Fin (2 ^ n) → ℂ)
    (hU : diagonal u ∈ unitaryGroup (Fin (2 ^ n)) ℂ) :
    let F := fun t : Fin (2 ^ (n - 1)) => diagonalPairFactor u t.val
    (List.ofFn F).length = 2 ^ (n - 1) ∧
      (∀ t, F t ∈ unitaryGroup (Fin (2 ^ n)) ℂ ∧
        (F t).IsTwoLevel ⟨2 * t.val, by have := two_pow_eq_twice_pred hn; omega⟩
          ⟨2 * t.val + 1, by have := two_pow_eq_twice_pred hn; omega⟩) ∧
      (∀ s t, Commute (F s) (F t)) ∧ (List.ofFn F).prod = diagonal u := by
  have hu := Pi.mem_unitary_iff.mp (diagonal_mem_unitary.mp hU)
  have hd := two_pow_eq_twice_pred hn
  have hnorm (i) : ‖u i‖ = 1 := CStarRing.norm_of_mem_unitary (hu i)
  refine ⟨List.length_ofFn, fun t => ⟨diagonalPairFactor_mem_unitaryGroup hnorm t.val,
    diagonalPairFactor_isTwoLevel u (by omega)⟩, fun s t => diagonalPairFactor_commute u s t, ?_⟩
  clear hnorm hu hU
  revert u
  rw [hd]
  exact prod_diagonalPairFactor

/-- A diagonal unitary in even dimension `2 * k` is the ordered product of exactly `k`
diagonal two-level unitaries. Factor `t` retains the original entries at coordinates
`2 * t` and `2 * t + 1` and acts as the identity elsewhere. The designated pairs are
disjoint, the factors commute, and the product retains every phase exactly. Identity
factors count; `k = 0` gives the empty product. In dimension `2 ^ n`, with `1 ≤ n`,
the factor count is `2 ^ (n - 1)`.

Source: A. Barenco et al., *Elementary gates for quantum computation*,
Phys. Rev. A 52 (1995), 3457–3467, Section 8, arXiv:quant-ph/9503016.
-/
theorem diagonal_unitary_factorization (k : ℕ) (u : Fin (2 * k) → ℂ)
    (hu : ∀ i, ‖u i‖ = 1) :
    let F := fun t : Fin k => diagonalPairFactor u t.val
    (List.ofFn F).length = k ∧
      (∀ t, F t ∈ unitaryGroup (Fin (2 * k)) ℂ ∧
        (F t).IsTwoLevel ⟨2 * t.val, by omega⟩ ⟨2 * t.val + 1, by omega⟩) ∧
      (∀ s t : Fin k, s ≠ t →
        Disjoint ({⟨2 * s.val, by omega⟩, ⟨2 * s.val + 1, by omega⟩} :
          Finset (Fin (2 * k)))
          {⟨2 * t.val, by omega⟩, ⟨2 * t.val + 1, by omega⟩}) ∧
      (∀ s t, Commute (F s) (F t)) ∧
      (List.ofFn F).prod = diagonal u ∧
      (∀ n : ℕ, 1 ≤ n → 2 * k = 2 ^ n →
        (List.ofFn F).length = 2 ^ (n - 1)) := by
  obtain ⟨hlength, hfactor, hcommute, hprod⟩ := diagonal_twoLevel_factorization u hu
  refine ⟨hlength, hfactor, fun s t hst => diagonalPairFactor_disjoint hst, hcommute, hprod,
    fun n hn hk => ?_⟩
  have := two_pow_eq_twice_pred hn
  omega

end Matrix
