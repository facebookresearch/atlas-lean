/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.EnumerationTopology.FujitaUnitSubducedCycleIndexTheorem
import Mathlib.Algebra.Group.Action.Option

@[expose] public section

namespace DomainsTest.Chemistry.EnumerationTopology

open Domains.Chemistry.EnumerationTopology
open WantedExt.Chemistry.EnumerationTopology

private def s2Subgroups : Fin 2 → Subgroup (Equiv.Perm (Fin 2)) :=
  fun i => if i = 0 then ⊥ else ⊤

private theorem perm_fin2_cases (x : Equiv.Perm (Fin 2)) :
    x = 1 ∨ x = Equiv.swap 0 1 := by
  decide +revert

private theorem s2Subgroups_uniq (H : Subgroup (Equiv.Perm (Fin 2))) :
    ∃! j, IsConjugateTo (· ∈ H) (s2Subgroups j) := by
  by_cases hswap : Equiv.swap (0 : Fin 2) 1 ∈ H
  · refine ⟨1, ⟨1, fun x => ?_⟩, ?_⟩
    · rw [inv_one, one_mul, mul_one, s2Subgroups]
      split_ifs with h
      · exact absurd h (by decide)
      · simp only [Subgroup.mem_top, iff_true]
        rcases perm_fin2_cases x with rfl | rfl
        · exact H.one_mem
        · exact hswap
    · rintro j ⟨g, hg⟩
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · have hx := (hg (Equiv.swap 0 1)).mp hswap
        rw [s2Subgroups] at hx
        split_ifs at hx with h
        · rw [Subgroup.mem_bot] at hx
          have hfalse : g * Equiv.swap (0 : Fin 2) 1 * g⁻¹ ≠ 1 := by
            intro h'
            have : Equiv.swap (0 : Fin 2) 1 = 1 := by
              calc Equiv.swap (0 : Fin 2) 1
                  = g⁻¹ * (g * Equiv.swap 0 1 * g⁻¹) * g := by group
                _ = 1 := by rw [h']; group
            exact absurd this (by decide)
          exact absurd hx hfalse
        · exact absurd rfl h
      · rfl
  · refine ⟨0, ⟨1, fun x => ?_⟩, ?_⟩
    · simp only [one_mul, inv_one, mul_one, s2Subgroups, ↓reduceIte, Subgroup.mem_bot]
      rcases perm_fin2_cases x with rfl | rfl
      · exact ⟨fun _ => rfl, fun _ => H.one_mem⟩
      · exact ⟨fun h => absurd h hswap, fun h => absurd h (by decide)⟩
    · rintro j ⟨g, hg⟩
      fin_cases j
      · rfl
      · have hx := (hg (Equiv.swap 0 1)).mpr (by simp [s2Subgroups])
        exact absurd hx hswap

example :
    let typ : MulAction.orbitRel.Quotient (Equiv.Perm (Fin 2)) (Option (Fin 2)) → Fin 2 :=
      fun q => Quotient.liftOn' q (fun x => match x with | none => 1 | some _ => 0)
        fun a b h => by
          obtain ⟨g, rfl⟩ := h
          rcases b with _ | b <;> rfl
    let M : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j =>
      (Nat.card {y : Equiv.Perm (Fin 2) ⧸ s2Subgroups j //
        ∀ k ∈ s2Subgroups i, k • y = y} : ℚ)
    let θ : Fin 2 → ℕ := ![2, 1]
    let F : Fin 2 → ℚ := fun i =>
      (Nat.card {f : Option (Fin 2) → Fin 2 // f ∈ contentMaps (Option (Fin 2)) (Fin 2) θ ∧
        ∀ k ∈ s2Subgroups i, ∀ x, f (k⁻¹ • x) = f x} : ℚ)
    let A : Fin 2 → ℚ := fun j =>
      (Nat.card {o : Isomers (Equiv.Perm (Fin 2)) (Option (Fin 2)) (Fin 2) θ //
        ∃ f, Quot.mk _ f = o ∧ IsConjugateTo
          (fun g => ∀ x, (f : Option (Fin 2) → Fin 2) (g⁻¹ • x) =
            (f : Option (Fin 2) → Fin 2) x) (s2Subgroups j)} : ℚ)
    M 1 0 = 0 ∧ M 1 1 = 1 ∧ 0 < M 0 0 ∧ IsUnit M.det ∧
      F 1 = (∏ᶠ α, ∏ᶠ o : MulAction.orbitRel.Quotient (s2Subgroups 1)
          (Equiv.Perm (Fin 2) ⧸ s2Subgroups (typ α)),
        MvPolynomial.psum (Fin 2) ℚ (Nat.card o.orbit)).coeff
          (Finsupp.equivFunOnFinite.symm θ) ∧
      F = Matrix.vecMul A M.transpose ∧ A = Matrix.vecMul F M.transpose⁻¹ ∧
      F 1 = 1 ∧ A 1 = 1 ∧
      A 0 + A 1 =
        (Nat.card (Isomers (Equiv.Perm (Fin 2)) (Option (Fin 2)) (Fin 2) θ) : ℚ) := by
  intro typ M θ F A
  have hmono : Monotone (fun j => Nat.card (s2Subgroups j)) := by
    intro a b hab
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    · exact le_rfl
    · dsimp only
      exact Nat.card_le_card_of_injective (fun x => ⟨x.1, by simp [s2Subgroups]⟩)
        fun x y h => Subtype.ext (Subtype.mk.inj h)
    · exact absurd hab (by decide)
    · exact le_rfl
  have htyp : ∀ α, ∃ x ∈ α.orbit, ∀ g : Equiv.Perm (Fin 2),
      g • x = x ↔ g ∈ s2Subgroups (typ α) := by
    intro α
    induction α using Quotient.inductionOn' with | h x =>
    rcases x with _ | x
    · refine ⟨none, by simp, fun g => ?_⟩
      simp [typ, s2Subgroups]
    · refine ⟨some 0, MulAction.orbitRel.Quotient.mem_orbit.mpr
        (Quotient.eq.mpr ⟨Equiv.swap 0 x, by simp [Equiv.swap_apply_right]⟩), fun g => ?_⟩
      simp only [typ, Quotient.liftOn'_mk'', s2Subgroups, ↓reduceIte, Subgroup.mem_bot]
      rcases perm_fin2_cases g with rfl | rfl
      · simp
      · simp [Equiv.Perm.ext_iff]
  obtain ⟨h0, h1, h2, hrest⟩ := fujita_usci (Equiv.Perm (Fin 2)) (Option (Fin 2)) (Fin 2) 1
    s2Subgroups s2Subgroups_uniq hmono rfl rfl typ htyp
  obtain ⟨hpol, hvec, hinv, hsum⟩ := hrest θ
  have hM11 : M 1 1 = 1 := by
    have e1 : {y : Equiv.Perm (Fin 2) ⧸ s2Subgroups 1 //
        ∀ k ∈ s2Subgroups 1, k • y = y} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨(1 : Equiv.Perm (Fin 2)), fun k _ => by
          rw [MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq]
          simp [s2Subgroups]⟩
        left_inv := fun ⟨y, _⟩ => Subtype.ext <| by
          induction y using Quotient.inductionOn'
          rw [Quotient.eq'', QuotientGroup.leftRel_apply]
          simp [s2Subgroups]
        right_inv := fun _ => rfl }
    dsimp only [M, Matrix.of_apply]
    rw [Nat.card_congr e1, Nat.card_unique]
    norm_num
  have hF1 : F 1 = 1 := by
    let f0 : Option (Fin 2) → Fin 2 := fun x => match x with | none => 1 | some _ => 0
    have hf0_mem : f0 ∈ contentMaps (Option (Fin 2)) (Fin 2) θ := by
      intro l
      fin_cases l
      · change Nat.card {x : Option (Fin 2) // f0 x = 0} = 2
        rw [Nat.card_eq_fintype_card]
        decide
      · change Nat.card {x : Option (Fin 2) // f0 x = 1} = 1
        rw [Nat.card_eq_fintype_card]
        decide
    have hf0_inv : ∀ k ∈ s2Subgroups 1, ∀ x, f0 (k⁻¹ • x) = f0 x := by
      intro k _ x
      rcases x with _ | x <;> rfl
    have eF1 : {f : Option (Fin 2) → Fin 2 // f ∈ contentMaps (Option (Fin 2)) (Fin 2) θ ∧
        ∀ k ∈ s2Subgroups 1, ∀ x, f (k⁻¹ • x) = f x} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨f0, hf0_mem, hf0_inv⟩
        left_inv := fun ⟨f, hf_mem, hf_inv⟩ => Subtype.ext <| funext fun x => by
          have h01 : f (some 1) = f (some 0) := by
            have := hf_inv (Equiv.swap 0 1) (by simp [s2Subgroups]) (some 0)
            simpa using this
          have hc0 : Fintype.card {y : Option (Fin 2) // f y = 0} = 2 := by
            simpa [θ] using hf_mem 0
          have hs0 : f (some 0) = 0 := by
            by_contra hne
            have hnone_only : ∀ y : Option (Fin 2), f y = 0 → y = none := by
              intro y hy
              rcases y with _ | y
              · rfl
              · rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl
                · exact absurd hy hne
                · exact absurd (h01.symm.trans hy) hne
            have hle : Fintype.card {y : Option (Fin 2) // f y = 0} ≤ 1 := by
              refine Fintype.card_le_of_injective (fun _ => ()) ?_
              intro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ _
              exact Subtype.ext ((hnone_only y₁ hy₁).trans (hnone_only y₂ hy₂).symm)
            omega
          have hs1 : f (some 1) = 0 := h01.trans hs0
          have hnone : f none = 1 := by
            have hn0 : f none ≠ 0 := by
              intro hfn
              have hall : Fintype.card {y : Option (Fin 2) // f y = 0} = 3 := by
                refine (Fintype.card_congr (Equiv.subtypeUnivEquiv fun y => ?_)).trans
                  (by decide)
                rcases y with _ | y
                · exact hfn
                · fin_cases y
                  · exact hs0
                  · exact hs1
              omega
            have hne : f none = 0 ∨ f none = 1 := by omega
            rcases hne with hfn | hfn
            · exact absurd hfn hn0
            · exact hfn
          rcases x with _ | x
          · exact hnone.symm
          · fin_cases x <;> [exact hs0.symm; exact hs1.symm]
        right_inv := fun _ => rfl }
    dsimp only [F]
    rw [Nat.card_congr eF1, Nat.card_unique]
    norm_num
  have hM10 : M 1 0 = 0 := h0 1 0 (by decide)
  have hA1 : A 1 = 1 := by
    have hrow : F 1 = Matrix.vecMul A M.transpose 1 := congrFun hvec 1
    rw [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two] at hrow
    change F 1 = A 0 * M 1 0 + A 1 * M 1 1 at hrow
    rw [hM10, hM11, hF1, mul_zero, zero_add, mul_one] at hrow
    exact hrow.symm
  refine ⟨h0 1 0 (by decide), hM11, h1 0, h2, hpol 1, hvec, hinv, hF1, hA1, ?_⟩
  change ∑ j : Fin 2, A j = _ at hsum
  rw [Fin.sum_univ_two] at hsum
  exact hsum

end DomainsTest.Chemistry.EnumerationTopology
