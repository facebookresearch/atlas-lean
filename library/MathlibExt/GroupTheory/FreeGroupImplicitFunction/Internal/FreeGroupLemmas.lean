/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.FreeGroup.Center
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import MathlibExt.GroupTheory.FreeGroup.CyclicEnds
import MathlibExt.GroupTheory.FreeGroup.Hopfian

/-!
# Two facts about free groups

Internal helpers for `MathlibExt.GroupTheory.FreeGroupImplicitFunction.Commutator`: malnormality of
centralizers, and freeness of a pair of elements that do not commute.
-/

public section

namespace MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal

open FreeGroup

variable {α : Type*}

private theorem cyclicLength_zpow [DecidableEq α] (x : FreeGroup α) (n : ℤ) :
    cyclicLength (x ^ n) = n.natAbs * cyclicLength x := by
  have nat (k : ℕ) : cyclicLength (x ^ k) = k * cyclicLength x := by
    cases k with
    | zero => simp [cyclicLength]
    | succ k =>
      rw [cyclicLength, ← pow_mul, show (k + 1) * 2 = (2 * k + 1) + 1 by omega,
        norm_pow_succ, norm_pow_succ]
      push_cast
      ring
  rcases Int.natAbs_eq n with e | e
  · rw [e, zpow_natCast, nat, Int.natAbs_natCast]
  · rw [e, zpow_neg, zpow_natCast, cyclicLength_inv, nat, Int.natAbs_neg, Int.natAbs_natCast]

-- Centralizers are malnormal: if a conjugate of `c ≠ 1` commutes with `c`, then the conjugating
-- element commutes with `c`.
theorem commute_of_commute_conj {c g : FreeGroup α} (hc : c ≠ 1)
    (h : Commute (g * c * g⁻¹) c) : Commute g c := by
  classical
  obtain ⟨x, i, j, hi, hj⟩ := IsFreeGroup.commute_iff_exists_zpow.mp h.symm
  have hx : x ≠ 1 := by
    rintro rfl
    exact hc (hi.trans (one_zpow _))
  have hlen := cyclicLength_conj g c
  rw [hj, hi, cyclicLength_zpow, cyclicLength_zpow] at hlen
  have he : j.natAbs = i.natAbs := by
    have hne : cyclicLength x ≠ 0 := by have := one_le_cyclicLength hx; omega
    exact_mod_cast mul_right_cancel₀ hne hlen
  rcases Int.natAbs_eq_natAbs_iff.mp he with e | e
  · rw [e, ← hi, mul_inv_eq_iff_eq_mul] at hj
    exact hj
  · rw [e, zpow_neg, ← hi, mul_inv_eq_iff_eq_mul] at hj
    have hs : (c * g) ^ 2 = g ^ 2 := by
      rw [pow_two, ← mul_assoc, mul_assoc c g c, hj, mul_inv_cancel_left, pow_two]
    have heq : c * g = g := pow_left_injective (by decide : 2 ≠ (0 : ℕ)) hs
    exact (hc (mul_right_cancel (heq.trans (one_mul g).symm))).elim

-- If two elements do not commute, then they are a free basis of the subgroup that they generate.
theorem lift_pair_injective {u v : FreeGroup α} (h : ¬ Commute u v) :
    Function.Injective (FreeGroup.lift ![u, v]) := by
  classical
  let f := FreeGroup.lift ![u, v]
  let H := f.range
  let s : FreeGroup (Fin 2) →* H := f.rangeRestrict
  let e := IsFreeGroup.toFreeGroup H
  have hsu : ((s (of 0) : H) : FreeGroup α) = u := by
    change f (of 0) = u
    simp [f]
  have hsv : ((s (of 1) : H) : FreeGroup α) = v := by
    change f (of 1) = v
    simp [f]
  have hB : Nontrivial (IsFreeGroup.Generators H) := by
    by_contra hB
    rw [not_nontrivial_iff_subsingleton] at hB
    obtain ⟨g, hg⟩ : IsCyclic (FreeGroup (IsFreeGroup.Generators H)) :=
      FreeGroup.isCyclic_iff_subsingleton.mpr hB
    obtain ⟨i, hi⟩ := hg (e (s (of 0)))
    obtain ⟨j, hj⟩ := hg (e (s (of 1)))
    have hc : s (of 0) * s (of 1) = s (of 1) * s (of 0) := by
      apply e.injective
      rw [_root_.map_mul, _root_.map_mul, ← hi, ← hj]
      exact (Commute.zpow_zpow_self g i j).eq
    have hc' := congrArg Subtype.val hc
    rw [Subgroup.coe_mul, Subgroup.coe_mul, hsu, hsv] at hc'
    exact h hc'
  obtain ⟨b₁, b₂, hb⟩ := exists_pair_ne (IsFreeGroup.Generators H)
  let ρ : FreeGroup (IsFreeGroup.Generators H) →* FreeGroup (Fin 2) :=
    FreeGroup.lift fun b => if b = b₁ then of 0 else if b = b₂ then of 1 else 1
  have hρ : Function.Surjective ρ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← FreeGroup.closure_range_of,
      Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨of b₁, by simp [ρ]⟩
    · exact ⟨of b₂, by simp [ρ, hb.symm]⟩
  have hψ : Function.Surjective (ρ.comp (e.toMonoidHom.comp s)) :=
    hρ.comp (e.surjective.comp f.rangeRestrict_surjective)
  have hinj := (IsFreeGroup.injective_of_surjective_of_fg_and_shift_not_injective.1
    (FreeGroup (Fin 2)) _ hψ).1
  have hs : Function.Injective s := fun a b hab => hinj (by simp [hab])
  exact fun a b hab => hs (Subtype.ext hab)

end MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal
