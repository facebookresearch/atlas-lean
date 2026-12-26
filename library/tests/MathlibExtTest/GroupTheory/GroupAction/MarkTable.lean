/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GroupAction.MarkTable
import Mathlib.Algebra.Group.Action.Option
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

namespace MathlibExtTest.GroupTheory.GroupAction.MarkTable

private def s2Subgroups : Fin 2 → Subgroup (Equiv.Perm (Fin 2)) :=
  fun i => if i = 0 then ⊥ else ⊤

private theorem perm_fin2_cases (x : Equiv.Perm (Fin 2)) :
    x = 1 ∨ x = Equiv.swap 0 1 := by
  decide +revert

private theorem s2Subgroups_uniq (H : Subgroup (Equiv.Perm (Fin 2))) :
    ∃! j, ∃ g : Equiv.Perm (Fin 2), ∀ x, x ∈ H ↔ g * x * g⁻¹ ∈ s2Subgroups j := by
  by_cases hswap : Equiv.swap (0 : Fin 2) 1 ∈ H
  · refine ⟨1, ⟨1, fun x => ?_⟩, ?_⟩
    · simp only [one_mul, inv_one, mul_one, s2Subgroups]
      split_ifs with h
      · exact absurd h (by decide)
      · simp only [Subgroup.mem_top, iff_true]
        rcases perm_fin2_cases x with rfl | rfl
        · exact H.one_mem
        · exact hswap
    · rintro j ⟨g, hg⟩
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · have hx := (hg (Equiv.swap 0 1)).mp hswap
        simp only [s2Subgroups, ↓reduceIte, Subgroup.mem_bot] at hx
        have h1 : Equiv.swap (0 : Fin 2) 1 = 1 := by
          calc Equiv.swap (0 : Fin 2) 1
              = g⁻¹ * (g * Equiv.swap 0 1 * g⁻¹) * g := by group
            _ = 1 := by rw [hx]; group
        exact absurd h1 (by decide)
      · rfl
  · refine ⟨0, ⟨1, fun x => ?_⟩, ?_⟩
    · simp only [one_mul, inv_one, mul_one, s2Subgroups, ↓reduceIte, Subgroup.mem_bot]
      rcases perm_fin2_cases x with rfl | rfl
      · exact ⟨fun _ => rfl, fun _ => H.one_mem⟩
      · exact ⟨fun h => absurd h hswap, fun h => absurd h (by decide)⟩
    · rintro j ⟨g, hg⟩
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · rfl
      · have hx := (hg (Equiv.swap 0 1)).mpr (by simp [s2Subgroups])
        exact absurd hx hswap

-- Exercise `orbitEquivQuotient`, `card_fixed_orbit_eq_card_fixed_quotient`,
-- `isUnit_det_markMatrix`, `burnside_mark_table`, and
-- `card_fixed_fun_content_eq_coeff_finprod` on `S₂ ↷ Option (Fin 2)`.
example :
    let typ : MulAction.orbitRel.Quotient (Equiv.Perm (Fin 2)) (Option (Fin 2)) → Fin 2 :=
      fun q => Quotient.liftOn' q (fun x => match x with | none => 1 | some _ => 0)
        fun a b h => by
          obtain ⟨g, rfl⟩ := h
          rcases b with _ | b <;> rfl
    let M : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j =>
      (Nat.card {q : Equiv.Perm (Fin 2) ⧸ s2Subgroups j //
        ∀ k ∈ s2Subgroups i, k • q = q} : ℚ)
    let F : Fin 2 → ℚ := fun i =>
      (Nat.card {y : Option (Fin 2) // ∀ k ∈ s2Subgroups i, k • y = y} : ℚ)
    let A : Fin 2 → ℚ := fun j =>
      (Nat.card {o : MulAction.orbitRel.Quotient (Equiv.Perm (Fin 2)) (Option (Fin 2)) //
        ∃ y, Quotient.mk'' y = o ∧ ∃ g : Equiv.Perm (Fin 2), ∀ x,
          x ∈ MulAction.stabilizer (Equiv.Perm (Fin 2)) y ↔
            g * x * g⁻¹ ∈ s2Subgroups j} : ℚ)
    M 1 0 = 0 ∧ 0 < M 0 0 ∧ IsUnit M.det ∧
      F = Matrix.vecMul A M.transpose ∧
      ∑ j, A j = (Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 2))
        (Option (Fin 2))) : ℚ) ∧
      Nat.card {x : Option (Fin 2) //
        Quotient.mk'' x = (Quotient.mk'' (some 0) :
          MulAction.orbitRel.Quotient (Equiv.Perm (Fin 2)) (Option (Fin 2))) ∧
          ∀ h ∈ s2Subgroups 0, h • x = x} =
        Nat.card {q : Equiv.Perm (Fin 2) ⧸ s2Subgroups 0 //
          ∀ h ∈ s2Subgroups 0, h • q = q} ∧
      (Nat.card {f : Option (Fin 2) → Fin 2 //
        (∀ l, Nat.card {x // f x = l} = (![2, 1] : Fin 2 → ℕ) l) ∧
        ∀ k ∈ s2Subgroups 1, ∀ x, f (k⁻¹ • x) = f x} : ℚ) =
        (∏ᶠ α, ∏ᶠ o : MulAction.orbitRel.Quotient (s2Subgroups 1)
            (Equiv.Perm (Fin 2) ⧸ s2Subgroups (typ α)),
          MvPolynomial.psum (Fin 2) ℚ (Nat.card o.orbit)).coeff
            (Finsupp.equivFunOnFinite.symm ![2, 1]) := by
  intro typ M F A
  have hmono : Monotone (fun j => Nat.card (s2Subgroups j)) := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact le_rfl
    · dsimp only
      exact Nat.card_le_card_of_injective (fun x => ⟨x.1, by simp [s2Subgroups]⟩)
        fun _ _ h => Subtype.ext (Subtype.mk.inj h)
    · exact absurd hab (by decide)
    · exact le_rfl
  have htyp : ∀ α, ∃ x ∈ α.orbit,
      MulAction.stabilizer (Equiv.Perm (Fin 2)) x = s2Subgroups (typ α) := by
    intro α
    induction α using Quotient.inductionOn' with | h x =>
    rcases x with _ | x
    · refine ⟨none, by simp, ?_⟩
      ext g
      simp [typ, s2Subgroups]
    · refine ⟨some 0, MulAction.orbitRel.Quotient.mem_orbit.mpr
        (Quotient.eq.mpr ⟨Equiv.swap 0 x, by simp [Equiv.swap_apply_right]⟩), ?_⟩
      ext g
      simp only [typ, Quotient.liftOn'_mk'', s2Subgroups, ↓reduceIte, Subgroup.mem_bot,
        MulAction.mem_stabilizer_iff]
      rcases perm_fin2_cases g with rfl | rfl
      · simp
      · simp [Equiv.Perm.ext_iff]
  let α₀ : MulAction.orbitRel.Quotient (Equiv.Perm (Fin 2)) (Option (Fin 2)) :=
    Quotient.mk'' (some 0)
  have hsome0 : ∃ x ∈ α₀.orbit,
      MulAction.stabilizer (Equiv.Perm (Fin 2)) x = s2Subgroups 0 := by
    refine ⟨some 0, MulAction.orbitRel.Quotient.mem_orbit.mpr rfl, ?_⟩
    ext g
    simp only [s2Subgroups, ↓reduceIte, Subgroup.mem_bot, MulAction.mem_stabilizer_iff]
    rcases perm_fin2_cases g with rfl | rfl <;> simp [Equiv.Perm.ext_iff]
  obtain ⟨hvec, hsum⟩ := MulAction.burnside_mark_table (Y := Option (Fin 2)) s2Subgroups
    s2Subgroups_uniq
  refine ⟨MulAction.mark_below_diag_zero s2Subgroups s2Subgroups_uniq hmono (by decide),
    MulAction.mark_diag_pos (s2Subgroups 0),
    MulAction.isUnit_det_markMatrix s2Subgroups s2Subgroups_uniq hmono,
    hvec, hsum,
    MulAction.card_fixed_orbit_eq_card_fixed_quotient α₀ (s2Subgroups 0) (s2Subgroups 0)
      hsome0,
    MulAction.card_fixed_fun_content_eq_coeff_finprod s2Subgroups typ htyp
      (s2Subgroups 1) ![2, 1]⟩

end MathlibExtTest.GroupTheory.GroupAction.MarkTable
