/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Missing residue classes of subset products

Orthogonality expresses the squared discrepancies of the subset-product counts in terms of
nonprincipal Dirichlet characters. A missing class contributes a full squared mean.
-/

namespace MathlibExt.NumberTheory.OneModDivisorDensity

open Finset

private def reduced (m : ℕ) := (range m).filter (m.Coprime ·)

private theorem orth {m : ℕ} [NeZero m] {a b : ℕ} (ha : a ∈ reduced m) (hb : b ∈ reduced m) :
    (∑ χ : DirichletCharacter ℂ m, χ a * star (χ b)) = if a = b then (m.totient : ℂ) else 0 := by
  have hc := (ZMod.isUnit_iff_coprime b m).mpr (mem_filter.mp hb).2.symm
  have he (χ : DirichletCharacter ℂ m) : χ a * star (χ b) = χ ((b : ZMod m)⁻¹) * χ a := by
    rw [mul_comm]
    congr 1
    apply mul_left_cancel₀ (MulChar.apply_ne_zero_iff.mpr hc)
    rw [← map_mul, ZMod.mul_inv_of_unit _ hc, map_one]
    change χ b * (starRingEnd ℂ) (χ b) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hn : ‖χ b‖ = 1 := by rw [← hc.unit_spec, χ.unit_norm_eq_one]
    simp [hn]
  simp_rw [he]
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hc]
  have hiff : ((b : ZMod m) = a) ↔ a = b := by
    rw [ZMod.natCast_eq_natCast_iff]
    exact ⟨fun h ↦ (h.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hb).1)
      (mem_range.mp (mem_filter.mp ha).1)).symm, fun h ↦ h ▸ Nat.ModEq.rfl⟩
  simp only [hiff]

private theorem collision_energy {ι : Type*} {m : ℕ} [NeZero m] (s : Finset ι) (r : ι → ℕ)
    (hr : ∀ i ∈ s, r i ∈ reduced m) :
    (∑ χ : DirichletCharacter ℂ m, ‖∑ i ∈ s, χ (r i)‖ ^ 2) =
      (m.totient : ℝ) * ∑ i ∈ s, ((s.filter (fun j ↦ r j = r i)).card : ℝ) := by
  classical
  apply Complex.ofReal_injective
  push_cast
  have he (χ : DirichletCharacter ℂ m) : (↑‖∑ i ∈ s, χ (r i)‖ : ℂ) ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, χ (r i) * star (χ (r j)) := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul_sum]
    rfl
  simp_rw [he]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  calc
    _ = ∑ j ∈ s, if r j = r i then (m.totient : ℂ) else 0 := by
      apply sum_congr rfl
      intro j hj
      simpa only [eq_comm (a := r i) (b := r j)] using orth (hr i hi) (hr j hj)
    _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

private theorem card_reduced (m : ℕ) : (reduced m).card = m.totient := rfl

open scoped Classical in
private theorem missing_energy {ι : Type*} {m : ℕ} [NeZero m] (s : Finset ι) (r : ι → ℕ)
    (hr : ∀ i ∈ s, r i ∈ reduced m) :
    (((reduced m \ s.image r).card : ℝ) * (s.card : ℝ) ^ 2) ≤ (m.totient : ℝ) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ m)).erase 1, ‖∑ i ∈ s, χ (r i)‖ ^ 2 := by
  classical
  let f (a : ℕ) : ℝ := (s.filter (fun i ↦ r i = a)).card
  let q : ℝ := m.totient
  let D : ℝ := s.card
  let A := reduced m
  let U := A \ s.image r
  have htotal : ∑ a ∈ A, f a = D := by
    dsimp [D, f]
    exact_mod_cast (card_eq_sum_card_fiberwise (fun i hi ↦ hr i hi)).symm
  have hpair : ∑ a ∈ A, (f a) ^ 2 = ∑ i ∈ s, f (r i) := by
    rw [← sum_fiberwise_of_maps_to' hr f]
    exact sum_congr rfl fun a _ ↦ by simp only [sum_const, nsmul_eq_mul, f, pow_two]
  have hzero (a : ℕ) (ha : a ∈ U) : f a = 0 := by
    have hn := (mem_sdiff.mp ha).2
    have he : s.filter (fun i ↦ r i = a) = ∅ := filter_eq_empty_iff.mpr fun i hi h ↦
      hn (mem_image.mpr ⟨i, hi, h⟩)
    simp [f, he]
  have hmain : ‖∑ i ∈ s, (1 : DirichletCharacter ℂ m) (r i)‖^2 = D ^ 2 := by
    have he (i : ι) (hi : i ∈ s) : (1 : DirichletCharacter ℂ m) (r i) = 1 :=
      MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr (mem_filter.mp (hr i hi)).2.symm)
    simp [sum_congr rfl he, D]
  let F (χ : DirichletCharacter ℂ m) := ‖∑ i ∈ s, χ (r i)‖^2
  have henergy := sum_erase_add univ F (mem_univ (1 : DirichletCharacter ℂ m))
  change (∑ χ ∈ univ.erase 1, F χ) + F 1 = _ at henergy
  rw [show F 1 = D ^ 2 from hmain, show (∑ χ, F χ) = q * ∑ a ∈ A, (f a) ^ 2 by
    rw [hpair]; exact collision_energy s r hr] at henergy
  have hbound : (U.card : ℝ) * D ^ 2 ≤ ∑ a ∈ A, (q * f a - D) ^ 2 := calc
    _ = ∑ a ∈ U, (q * f a - D) ^ 2 := by
      symm
      calc
        _ = ∑ _ ∈ U, D ^ 2 := sum_congr rfl fun a ha ↦ by rw [hzero a ha]; ring
        _ = _ := by simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ ↦ sq_nonneg _)
  have heval : (∑ a ∈ A, (q * f a - D) ^ 2) = q ^ 2 * (∑ a ∈ A, (f a) ^ 2) - q * D ^ 2 := by
    calc
      _ = ∑ a ∈ A, ((q ^ 2 * (f a) ^ 2 - (2 * q * D) * f a) + D ^ 2) := sum_congr rfl fun a _ ↦
        by ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, htotal, sum_const, nsmul_eq_mul,
          show (A.card : ℝ) = q from rfl]
        ring
  change (U.card : ℝ) * D ^ 2 ≤ q * ∑ χ ∈ univ.erase 1, F χ
  rw [heval] at hbound
  nlinarith [congrArg (q * ·) henergy]

/-- **Uncovered reduced residues.** For a modulus $m$ and finite set $S$ of natural numbers,
these are the integers $0\le a<m$ coprime to $m$ that are not the residue of the product
of any subset of $S$, including the empty subset. -/
@[expose] public def uncoveredResidues (m : ℕ) (s : Finset ℕ) : Finset ℕ :=
  ((range m).filter (m.Coprime ·)) \ s.powerset.image (fun v ↦ (∏ p ∈ v, p) % m)

open scoped Classical in
/-- **Spectral bound for uncovered residues.** For $m>0$ and a finite set $S$ of integers
coprime to $m$, let $U$ be the number of uncovered reduced residues and $D=2^{|S|}$.
Then $UD^2$ is at most $\varphi(m)$ times the sum over the nonprincipal characters $\chi$
of $|\prod_{p\in S}(1+\chi(p))|^2$. -/
public theorem uncovered_mul_sq_le {m : ℕ} [NeZero m] (s : Finset ℕ) (hc : ∀ p ∈ s, p.Coprime m) :
    ((uncoveredResidues m s).card : ℝ) * ((2 : ℝ) ^ s.card) ^ 2 ≤ (m.totient : ℝ) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ m)).erase 1, ‖∏ p ∈ s, (1 + χ p)‖^2 := by
  classical
  let r (v : Finset ℕ) := (∏ p ∈ v, p) % m
  have hr (v : Finset ℕ) (hv : v ∈ s.powerset) : r v ∈ reduced m := by
    have h := Nat.coprime_prod_left_iff.mpr (fun p hp ↦ hc p (mem_powerset.mp hv hp))
    apply mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m))), ?_⟩
    exact Nat.Coprime.symm ((Nat.mod_modEq _ m).gcd_eq.trans h)
  have hf (χ : DirichletCharacter ℂ m) : ∑ v ∈ s.powerset, χ (r v) = ∏ p ∈ s, (1 + χ p) := by
    rw [prod_one_add]
    apply sum_congr rfl
    intro v _
    have he := (ZMod.natCast_eq_natCast_iff (r v) (∏ p ∈ v, p) m).mpr (Nat.mod_modEq _ m)
    rw [he, Nat.cast_prod, map_prod]
  simpa only [card_powerset, Nat.cast_pow, Nat.cast_ofNat, hf, uncoveredResidues, reduced, r] using
    missing_energy s.powerset r hr

end MathlibExt.NumberTheory.OneModDivisorDensity
