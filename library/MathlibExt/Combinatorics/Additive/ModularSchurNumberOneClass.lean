/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.ModularSchurNumbers
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import MathlibExt.Combinatorics.Additive.SingletonSumFreeMod

/-!
# The one-class modular Schur number

With one color, the entire interval must be sum-free. The first possible obstruction after the
singleton comes from `{1, 2}`: its sums of `l` terms fill the integer interval from `l` to `2 * l`.
-/

namespace MetaMathlibExt

private theorem oneClass_iff {m l n : ℕ} :
    HasSumFreePartitionMod m 1 l n ↔ IsSumFreeMod m l (Set.Icc 1 (n : ℤ)) := by
  have class_eq (c : ℕ → Fin 1) (j : Fin 1) :
      {x : ℤ | ∃ a : ℕ, 1 ≤ a ∧ a ≤ n ∧ c a = j ∧ x = a} = Set.Icc 1 (n : ℤ) := by
    ext x
    constructor
    · rintro ⟨a, ha, han, _, rfl⟩
      exact ⟨by exact_mod_cast ha, by exact_mod_cast han⟩
    · rintro ⟨hx, hxn⟩
      exact ⟨x.toNat, by omega, by omega, Subsingleton.elim _ _, by omega⟩
  constructor
  · rintro ⟨c, hc⟩
    simpa only [class_eq] using hc 0
  · exact fun h => ⟨fun _ => 0, fun j => by simpa only [class_eq] using h⟩

-- Taking `t` twos and `l - t` ones realizes the sum `l + t`, even at either endpoint.
private theorem exists_pair_sum {l t : ℕ} (ht : t ≤ l) :
    ∃ x : Fin l → ℤ, (∀ i, x i ∈ Set.Icc (1 : ℤ) 2) ∧ ∑ i, x i = (l : ℤ) + t := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  refine ⟨Fin.append (fun _ : Fin t => (2 : ℤ)) (fun _ : Fin s => 1), ?_, ?_⟩
  · simp [Fin.forall_fin_add]
  · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Fin.sum_const, nsmul_eq_mul,
      Int.natCast_add, mul_one]
    omega

private theorem pair_collision {l m : ℕ} (hm : 2 ≤ m) (h : l = 2 ∨ m + 1 ≤ 2 * l) :
    ∃ t : ℕ, t ≤ l ∧ ∃ y ∈ Set.Icc (1 : ℤ) 2, (l : ℤ) + t ≡ y [ZMOD m] := by
  rcases h with rfl | h
  · exact ⟨0, by decide, 2, by decide, by simp⟩
  by_cases hl : l ≤ m + 1
  · -- The sum `m + 1` lies between `l` and `2 * l`.
    refine ⟨m + 1 - l, by omega, 1, by decide, ?_⟩
    rw [show (l : ℤ) + (↑(m + 1 - l) : ℤ) = m + 1 by omega]
    exact Int.modulus_add_modEq_iff.mpr Int.ModEq.rfl
  · -- A full residue period fits: take the least nonnegative residue of `1 - l` twos.
    obtain ⟨t, ht, hmod⟩ := Int.existsUnique_equiv_nat (1 - (l : ℤ)) (by omega : 0 < (m : ℤ))
    exact ⟨t, by omega, 1, by decide, by simpa using hmod.add_left (l : ℤ)⟩

private theorem pair_sumFree {l m : ℕ} (hl : 2 < l) (hm : 2 * l ≤ m) :
    IsSumFreeMod m l (Set.Icc (1 : ℤ) 2) := by
  intro x hx y hy hmod
  have hlo : (l : ℤ) ≤ ∑ i, x i := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hx i).1)
  have hhi : ∑ i, x i ≤ (l : ℤ) * 2 := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hx i).2)
  obtain ⟨hy₁, hy₂⟩ := hy
  -- The difference between the sum and its target is positive and strictly below the modulus.
  have := Int.le_of_dvd (by omega : 0 < ∑ i, x i - y) hmod.symm.dvd
  omega

/-- **When the one-class modular Schur number equals one.** Let $l$ and $m$ be natural numbers with
$l \ge 2$, $m \ge 2$ and $l \not\equiv 1 \pmod m$. Then the generalized Schur number $S_m(1, l)$
modulo $m$ equals $1$ if and only if $l = 2$ or $2l \ge m + 1$.

Source: Jourdan D'orville, Kai An Sim, Kok Bin Wong, and Chee Kit Ho, *Modular
Generalizations of Schur Numbers*, INTEGERS 25 (2025), Article A62, Theorem 5
(`integers-2025-A62-thm-5`). -/
public theorem modularSchurNumber_one_eq_one_iff (l m : ℕ) (hl : 2 ≤ l) (hm : 2 ≤ m)
    (hlm : ¬ l ≡ 1 [MOD m]) :
    modularSchurNumber m 1 l = 1 ↔ l = 2 ∨ m + 1 ≤ 2 * l := by
  constructor
  · intro heq
    by_contra! h
    have hbounded : BddAbove {n : ℕ | HasSumFreePartitionMod m 1 l n} := by
      refine ⟨m - 1, fun n hn => ?_⟩
      by_contra! hnm
      exact not_isSumFreeMod_of_dvd_mem m l
        (show (m : ℤ) ∈ Set.Icc 1 (n : ℤ) from ⟨by omega, by omega⟩)
        (dvd_refl _) (oneClass_iff.mp hn)
    have htwo : HasSumFreePartitionMod m 1 l 2 :=
      oneClass_iff.mpr (pair_sumFree (by omega) (by omega))
    have hle : 2 ≤ modularSchurNumber m 1 l := le_csSup hbounded htwo
    omega
  · intro h
    apply IsGreatest.csSup_eq
    constructor
    · apply oneClass_iff.mpr
      rw [Nat.cast_one, Set.Icc_self]
      by_contra hn
      exact hlm ((not_isSumFreeMod_singleton_one_iff m l (by omega)).mp hn)
    · intro n hn
      by_contra! htwo
      obtain ⟨t, ht, y, hy, hmod⟩ := pair_collision hm h
      obtain ⟨x, hx, hsum⟩ := exists_pair_sum ht
      have hsub : Set.Icc (1 : ℤ) 2 ⊆ Set.Icc 1 (n : ℤ) := Set.Icc_subset_Icc_right (by omega)
      exact (oneClass_iff.mp hn) x (fun i => hsub (hx i)) y (hsub hy) (hsum ▸ hmod)

end MetaMathlibExt
