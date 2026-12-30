/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DisjointUnitSums.Separation
public import MathlibExt.NumberTheory.DisjointUnitSums.GreedyPacking
public import MathlibExt.NumberTheory.DisjointUnitSums.AvailableMass
public import MathlibExt.NumberTheory.DisjointUnitSums.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Completing near-unit sums

Given `Budget` and a system of labels, denominators in the stock and in
the two corrections lie between one and `N`. Prime-power corrections
have mass at most `1 / T^10` in each group. Starting each group with stock
of weight between `1 - 3/T^10` and `1 - 2/T^10` leaves a gap small enough
to finish with the factorial expansion after multiplication by the group's
large reserved prime.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.DisjointUnitSums

open EventuallyGreedyEgyptianUnderapproxErdosProblem206Wanted
  renaming unitFractionSum → weight
open Finset Real

/-- Cutoffs `10 ≤ T ≤ Y ≤ N` and `T^10 ≤ X` with `σ > 0` and `Supply σ T`. The size bounds are
`Y N^σ T^25 ≤ N` and `T^7 T! ≤ N`, and the `N`th harmonic number is at most `T^3`. -/
structure Budget (N X Y T : ℕ) (σ : ℝ) : Prop where
  ht : 10 ≤ T
  small : T ^ 10 ≤ X
  lo : T ≤ Y
  hi : Y ≤ N
  pos : 0 < σ
  size : (Y : ℝ) * (N : ℝ) ^ σ * (T : ℝ) ^ 25 ≤ N
  last : T ^ 7 * T.factorial ≤ N
  total : (harmonic N : ℝ) ≤ (T : ℝ) ^ 3
  supply : Supply σ T

variable {N X Y T k : ℕ} {σ : ℝ} {U A : Finset ℕ}

namespace Budget

variable (h : Budget N X Y T σ) (L : Labels T k) {i : Fin k}

include h in
private theorem bounded (hu : Repairs L.R σ T Y (L.B i) U) : U ⊆ Icc 1 N := by
  intro n hn
  obtain ⟨q, hq, p, a, d, hp, he, _, hd, rfl⟩ := hu n hn
  obtain ⟨hl, hh⟩ := mem_Ioc.mp hq
  have hpq : p ≤ q := he ▸ le_self_pow₀ hp.one_le (Nat.succ_ne_zero a)
  have hlo : 0 < q := (Nat.zero_le T).trans_lt hl
  have hb : 0 < label (L.B i) :=
    (pow_pos ((by decide : 0 < 10).trans_le h.ht) _).trans_le (L.bounds i).1
  refine mem_Icc.mpr ⟨Nat.mul_pos (Nat.mul_pos hlo hb) hd.pos, ?_⟩
  obtain ⟨m, j, rfl, _, _, hm, _, _, hj, _⟩ := hd
  have hm' := hm.trans (rpow_le_rpow (by positivity)
    (Nat.cast_le.mpr (hpq.trans (hh.trans h.hi))) h.pos.le)
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  calc
    _ ≤ (Y : ℝ) * T ^ 24 * ((N : ℝ) ^ σ * T) := by
      have hb : (label (L.B i) : ℝ) ≤ (T : ℝ) ^ 24 := by exact_mod_cast (L.bounds i).2
      have hj' : (2 : ℝ) ^ j ≤ T := by exact_mod_cast hj
      gcongr
    _ = (Y : ℝ) * (N : ℝ) ^ σ * T ^ 25 := by ring
    _ ≤ N := h.size

include h in
private theorem light (hu : Repairs L.R σ T Y (L.B i) U) : weight U ≤ ((T : ℝ) ^ 10)⁻¹ := by
  have ht : (1 : ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T from (by decide : 1 ≤ 10).trans h.ht)
  have hb : 0 < label (L.B i) :=
    (pow_pos ((by decide : 0 < 10).trans_le h.ht) _).trans_le (L.bounds i).1
  have hn : 0 ≤ (harmonic N : ℝ) := by rw [harmonic_eq_sum_Icc]; positivity
  refine (hu.weight_le (h.bounded L hu) h.hi).trans ?_
  rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ ≤ ((T : ℝ) ^ 3) ^ 2 * T ^ 10 := by gcongr; exact h.total
    _ ≤ (T : ℝ) ^ 20 := by
      rw [← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ ht (by decide)
    _ ≤ label (L.B i) := by exact_mod_cast (L.bounds i).1

private theorem margin {T : ℕ} (ht : 10 ≤ T) :
    (T : ℝ) ^ 7 * (3 * ((T : ℝ) ^ 10)⁻¹) < 1 := by
  have h : (10 : ℝ) ≤ T := by exact_mod_cast ht
  have h' : (3 : ℝ) < (T : ℝ) ^ 3 :=
    lt_of_lt_of_le (by linarith : (3 : ℝ) < T) (le_self_pow₀ (by linarith) (by decide))
  have ht' : (0 : ℝ) < T := by linarith
  rw [← mul_assoc, ← div_eq_mul_inv, div_lt_one (by positivity)]
  simpa only [← pow_add] using mul_lt_mul_of_pos_left h' (pow_pos ht' 7)

include h in
private theorem complete (i : Fin k) (ha : A ⊆ stock L.R X Y N)
    (hl : 1 - 3 * ((T : ℝ) ^ 10)⁻¹ ≤ weight A)
    (hu : weight A ≤ 1 - 3 * ((T : ℝ) ^ 10)⁻¹ + ((T : ℝ) ^ 10)⁻¹) :
    ∃ U F : Finset ℕ, Repairs L.R σ T Y (L.B i) U ∧ (∀ n ∈ F, Final T (L.τ i) n) ∧
      A ∪ (U ∪ F) ⊆ Icc 1 N ∧ mass (A ∪ (U ∪ F)) = 1 := by
  have ht : 0 < T := (by decide : 0 < 10).trans_le h.ht
  have hfree (n) (hn : n ∈ A) := (mem_stock.mp (ha hn)).2.2.1
  have hden : Clears (denom L.R T Y) (mass A) :=
    ⟨_, clear_sum (denom_pos _ _ _) fun n hn =>
      (mem_stock.mp (ha hn)).2.2.2.dvd (hfree n hn)⟩
  obtain ⟨U, hU, hc⟩ := descent L.odd L.sparse (L.tag i) h.supply ht h.lo hden
  have hs : mass A + mass U ≤ 1 := by
    apply Rat.cast_le (K := ℝ) |>.mp
    rw [Rat.cast_add, Rat.cast_one, cast_mass, cast_mass]
    linarith [h.light L hU, show (0 : ℝ) ≤ ((T : ℝ) ^ 10)⁻¹ by positivity]
  have hτ := (L.odd _ (L.large i).1).1.pos
  have hg : (L.τ i : ℚ) * (1 - (mass A + mass U)) < 1 := by
    apply Rat.cast_lt (K := ℝ) |>.mp
    push_cast
    rw [cast_mass, cast_mass]
    refine lt_of_le_of_lt ?_ (margin h.ht)
    exact mul_le_mul (by exact_mod_cast (L.large i).2.2)
      (by linarith [show 0 ≤ weight U by unfold weight; positivity]) (by
        have h' := Rat.cast_le (K := ℝ) |>.mpr hs
        rw [Rat.cast_add, Rat.cast_one, cast_mass, cast_mass] at h'
        exact sub_nonneg.mpr h') (by positivity)
  obtain ⟨F, hf, he⟩ := fill_gap hτ hc hs hg
  refine ⟨U, F, hU, hf, union_subset (fun n hn => mem_Icc.mpr (mem_stock.mp (ha hn)).1)
    (union_subset (h.bounded L hU) ?_), ?_⟩
  · intro n hn
    obtain ⟨d, hd, hd', rfl⟩ := hf n hn
    exact mem_Icc.mpr ⟨Nat.mul_pos hτ hd, (Nat.mul_le_mul (L.large i).2.2
      (Nat.le_of_dvd (Nat.factorial_pos _) hd')).trans h.last⟩
  · rwa [mass, sum_union (L.initial hfree hU hf), sum_union (L.different hU hf), ← add_assoc]

include h in
/-- Given the cutoff and supply bounds in `Budget` and a system of `k`
labels, reciprocal mass at least `k` in the stock suffices for `k` disjoint
unit sums on the positive integers at most `N`. -/
theorem construct (hw : (k : ℝ) ≤ weight (stock L.R X Y N)) :
    DisjointUnitSumsCountErdosProblem296Wanted.HasDisjointUnitSums N k := by
  have ht : 0 < T := (by decide : 0 < 10).trans_le h.ht
  let e := ((T : ℝ) ^ 10)⁻¹
  have he : 0 ≤ e := by unfold e; positivity
  have he' : 3 * e < 1 := by
    have h₁ : (1 : ℝ) ≤ T := by exact_mod_cast ht
    refine lt_of_le_of_lt ?_ (margin h.ht)
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ h₁)
  have hx (n) (hn : n ∈ stock L.R X Y N) : (n : ℝ)⁻¹ ≤ e := by
    apply inv_anti₀ (by positivity)
    exact_mod_cast h.small.trans (mem_stock.mp hn).2.1.le
  obtain ⟨A, ha, hd⟩ := pack he (sub_pos.mpr he') (by linarith) hw hx
  choose U F hu hf hs hm using fun i =>
    h.complete L i (ha i).1 (ha i).2.1 (ha i).2.2
  exact ⟨fun i => A i ∪ (U i ∪ F i), hs, hm,
    L.separate (fun i _ hn => (mem_stock.mp ((ha i).1 hn)).2.2.1) hd hu hf⟩

end Budget
end MathlibExt.NumberTheory.DisjointUnitSums
