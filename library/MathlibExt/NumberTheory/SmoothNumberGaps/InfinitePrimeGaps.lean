/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Gaps between smooth numbers over infinitely many primes (Erdős Problem 240)

Erdős Problem 240 (Wintner): is there an infinite set of primes `P` such that, if `a₁ < a₂ < ⋯` are
the integers divisible only by primes in `P`, then `aᵢ₊₁ - aᵢ → ∞`?
-/

module

public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Filter.AtTopBot.Basic
import MathlibExt.NumberTheory.SmoothNumberGaps.PrimitiveSmoothPairs
import MathlibExt.NumberTheory.SmoothNumberGaps.FiniteSupportGaps

@[expose] public section

namespace MathlibExt.NumberTheory.SmoothNumberGapsInfinitePrimesErdosProblem240Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #240, https://www.erdosproblems.com/240 (status
PROVED). UnsolvedMath record UM-30006788 (`EP-240`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The integers are the `n ≥ 1` with all prime factors in `P` (including `1`), enumerated by `Nat.nth`;
the set is infinite because `P` is nonempty.
-/

open Filter

/-- `n ≥ 1` is divisible only by primes in `P`. -/
def IsSmoothOver (P : Set ℕ) (n : ℕ) : Prop :=
  0 < n ∧ ∀ p ∈ n.primeFactors, p ∈ P

/-- Erdős Problem 240: there is an infinite set `P` of primes such that the integers
`a₁ < a₂ < ⋯` divisible only by primes in `P` satisfy `aᵢ₊₁ - aᵢ → ∞`. -/
def infinitePrimeSetSmoothGapsTendToInfinity : Prop :=
  ∃ P : Set ℕ, P.Infinite ∧ (∀ p ∈ P, p.Prime) ∧
    Tendsto (fun i => Nat.nth (IsSmoothOver P) (i + 1) - Nat.nth (IsSmoothOver P) i) atTop atTop

/-!
At stage `n` we insert a prime larger than `n + 2`, so the union is infinite.
Every coprime pair supported after that step with positive gap at most `n`
was already supported before it. For general pairs the gcd divides the gap.
-/

private theorem stable_support :
    ∃ P : Set ℕ, P.Infinite ∧ (∀ p ∈ P, p.Prime) ∧
      ∀ H : ℕ, ∃ S : Finset ℕ, ∀ x y, IsSmoothOver P x → IsSmoothOver P y →
        x < y → y ≤ x + H → x.Coprime y → x.primeFactors ⊆ S ∧ y.primeFactors ⊆ S := by
  let A := {S : Finset ℕ // 2 ∉ S}
  have step (s : A) (n : ℕ) := SmoothNumberGaps.extend_support s.val s.property n
  choose p hp hprime hstep using step
  let S : ℕ → A := Nat.rec ⟨∅, by simp⟩ fun n s =>
    ⟨insert (p s n) s.val, by
      have := hp s n
      exact fun h => s.property ((Finset.mem_insert.mp h).resolve_left (by omega))⟩
  have he (n) : (S (n + 1)).val = insert (p (S n) n) (S n).val := rfl
  have hmono : Monotone (fun n => (S n).val) := monotone_nat_of_le_succ fun n =>
    Finset.subset_insert _ _
  let P : Set ℕ := ⋃ n, ((S n).val : Set ℕ)
  have hfin (x : ℕ) (hx : IsSmoothOver P x) : ∃ n, x.primeFactors ⊆ (S n).val := by
    obtain ⟨I, hI, hsub⟩ := Set.finite_subset_iUnion x.primeFactors.finite_toSet
      (show (x.primeFactors : Set ℕ) ⊆ P from fun q hq => hx.2 q hq)
    obtain ⟨n, hn⟩ := hI.bddAbove
    refine ⟨n, fun q hq => ?_⟩
    obtain ⟨i, hi, hmem⟩ := Set.mem_iUnion₂.mp (hsub hq)
    exact hmono (hn hi) hmem
  refine ⟨P, Set.infinite_of_forall_exists_gt ?_, ?_, fun H =>
    ⟨(S H).val, fun x y hx hy hxy hh hc => ?_⟩⟩
  · intro n
    refine ⟨p (S n) n, Set.mem_iUnion.mpr ⟨n + 1, Finset.mem_insert_self ..⟩, ?_⟩
    exact (Nat.le_add_right _ _).trans_lt (hp _ _)
  · intro q hq
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hq
    change q ∈ (S n).val at hn
    induction n with
    | zero => exact (Finset.notMem_empty q hn).elim
    | succ n ih =>
      rw [he] at hn
      rcases Finset.mem_insert.mp hn with rfl | hn
      · exact hprime _ _
      · exact ih hn
  · obtain ⟨i, hi⟩ := hfin x hx
    obtain ⟨j, hj⟩ := hfin y hy
    suffices ∀ n, x.primeFactors ⊆ (S n).val → y.primeFactors ⊆ (S n).val →
        x.primeFactors ⊆ (S H).val ∧ y.primeFactors ⊆ (S H).val from
      this (max i j) (hi.trans (hmono (le_max_left _ _))) (hj.trans (hmono (le_max_right _ _)))
    intro n
    induction n with
    | zero =>
      intro h₁ h₂
      exact ⟨h₁.trans (hmono (Nat.zero_le _)), h₂.trans (hmono (Nat.zero_le _))⟩
    | succ n ih =>
      intro h₁ h₂
      by_cases hn : H ≤ n
      · exact (hstep (S n) n x y hx.1 hxy (hh.trans (Nat.add_le_add_left hn x)) hc h₁ h₂).elim ih
      · have hle := hmono (by omega : n + 1 ≤ H)
        exact ⟨h₁.trans hle, h₂.trans hle⟩

private theorem pair_bound {P : Set ℕ} {H : ℕ} {S : Finset ℕ}
    (hs : ∀ x y, IsSmoothOver P x → IsSmoothOver P y → x < y → y ≤ x + H → x.Coprime y →
      x.primeFactors ⊆ S ∧ y.primeFactors ⊆ S) :
    ∃ M : ℕ, ∀ x y, IsSmoothOver P x → IsSmoothOver P y → x < y → y ≤ x + H → x ≤ M := by
  obtain ⟨N, hN⟩ := SmoothNumberGaps.finite_support_gap_bound S H
  refine ⟨H * N, fun x y hx hy hxy hh => ?_⟩
  let g := x.gcd y
  have hg : 0 < g := Nat.gcd_pos_of_pos_left y hx.1
  have gx : g ∣ x := Nat.gcd_dvd_left _ _
  have gy : g ∣ y := Nat.gcd_dvd_right _ _
  have hle : g ≤ H := (Nat.le_of_dvd (Nat.sub_pos_of_lt hxy)
    (Nat.dvd_sub gy gx)).trans (by omega)
  have hlt : x / g < y / g :=
    Nat.lt_of_mul_lt_mul_left (a := g) (by rwa [Nat.mul_div_cancel' gx, Nat.mul_div_cancel' gy])
  have hhi : y / g ≤ x / g + H := by
    apply Nat.le_of_mul_le_mul_left _ hg
    rw [Nat.mul_div_cancel' gy, Nat.mul_add, Nat.mul_div_cancel' gx]
    exact hh.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hg) _)
  have hu : IsSmoothOver P (x / g) := ⟨Nat.div_gcd_pos_of_pos_left _ hx.1, fun q hq =>
    hx.2 q (Nat.primeFactors_mono (Nat.div_dvd_of_dvd gx) hx.1.ne' hq)⟩
  have hv : IsSmoothOver P (y / g) := ⟨hu.1.trans hlt, fun q hq =>
    hy.2 q (Nat.primeFactors_mono (Nat.div_dvd_of_dvd gy) hy.1.ne' hq)⟩
  obtain ⟨h₁, h₂⟩ := hs _ _ hu hv hlt hhi (Nat.coprime_div_gcd_div_gcd hg)
  exact (Nat.mul_div_cancel' gx).symm.trans_le
    (Nat.mul_le_mul hle (hN _ _ hu.1 hlt hhi h₁ h₂))

/--
Resolved true: Tijdeman proved that there is an infinite set of primes `P` with `aᵢ₊₁ - aᵢ → ∞`;
erdosproblems.com/240 lists the problem as proved. His Theorem 7 gives more, not proved here: for
every `ε > 0` some such `P` has `aᵢ₊₁ - aᵢ ≫ aᵢ^{1 - ε}`. Source: T. F. Bloom, Erdős Problems,
Problem #240, https://www.erdosproblems.com/240 (status PROVED); resolution:
R. Tijdeman, On integers with many small prime factors, Compositio Math. 26 (1973), 319-330,
erdosproblems.com/240: Tijdeman proved that for every ε > 0 there is an infinite set of primes P
with a_{i+1} - a_i ≫ a_i^{1-ε}, http://www.numdam.org/item/CM_1973__26_3_319_0/.
-/
public theorem infinitePrimeSetSmoothGapsTendToInfinity_holds :
    infinitePrimeSetSmoothGapsTendToInfinity := by
  obtain ⟨P, hP, hp, hs⟩ := stable_support
  have hi : (Set.ofPred (IsSmoothOver P)).Infinite := by
    apply hP.mono
    intro p h
    have hpr := hp p h
    refine ⟨hpr.pos, fun q hq => ?_⟩
    rw [hpr.primeFactors, Finset.mem_singleton] at hq
    exact hq.symm ▸ h
  have hmono := Nat.nth_strictMono hi
  refine ⟨P, hP, hp, tendsto_atTop.mpr fun H => ?_⟩
  obtain ⟨S, hS⟩ := hs H
  obtain ⟨M, hM⟩ := pair_bound hS
  filter_upwards [eventually_ge_atTop (M + 1)] with i hiM
  have hlt := hmono (Nat.lt_succ_self i)
  have hi' : i ≤ Nat.nth (IsSmoothOver P) i := hmono.id_le i
  have h := hM _ _ (Nat.nth_mem_of_infinite hi i) (Nat.nth_mem_of_infinite hi (i + 1)) hlt
  omega

end MathlibExt.NumberTheory.SmoothNumberGapsInfinitePrimesErdosProblem240Wanted
