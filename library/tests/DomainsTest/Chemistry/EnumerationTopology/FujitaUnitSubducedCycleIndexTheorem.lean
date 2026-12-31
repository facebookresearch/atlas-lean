/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.EnumerationTopology.FujitaUnitSubducedCycleIndexTheorem
import Mathlib.Algebra.Group.Action.Option
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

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
        simp only [s2Subgroups, ↓reduceIte, Subgroup.mem_bot] at hx
        have hfalse : Equiv.swap (0 : Fin 2) 1 = 1 := by
          calc Equiv.swap (0 : Fin 2) 1
              = g⁻¹ * (g * Equiv.swap 0 1 * g⁻¹) * g := by group
            _ = 1 := by rw [hx]; group
        exact absurd hfalse (by decide)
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

private def basisMap (x₀ : Option (Fin 2)) : Option (Fin 2) → Fin 2 :=
  fun y => if y = x₀ then 1 else 0

private theorem basisMap_mem (x₀ : Option (Fin 2)) :
    basisMap x₀ ∈ contentMaps (Option (Fin 2)) (Fin 2) ![2, 1] := by
  intro l
  rcases x₀ with _ | x₀ <;> fin_cases l
  · change Nat.card {x : Option (Fin 2) // basisMap none x = 0} = 2
    rw [Nat.card_eq_fintype_card]; decide
  · change Nat.card {x : Option (Fin 2) // basisMap none x = 1} = 1
    rw [Nat.card_eq_fintype_card]; decide
  · fin_cases x₀ <;> change Nat.card {x : Option (Fin 2) // basisMap _ x = 0} = 2 <;>
      rw [Nat.card_eq_fintype_card] <;> decide
  · fin_cases x₀ <;> change Nat.card {x : Option (Fin 2) // basisMap _ x = 1} = 1 <;>
      rw [Nat.card_eq_fintype_card] <;> decide

private theorem contentMaps_eq_basisMap {f : Option (Fin 2) → Fin 2}
    (hf : f ∈ contentMaps (Option (Fin 2)) (Fin 2) ![2, 1]) :
    ∃! x₀ : Option (Fin 2), f = basisMap x₀ := by
  have hc1 : Fintype.card {x : Option (Fin 2) // f x = 1} = 1 := by
    simpa [Nat.card_eq_fintype_card] using hf 1
  obtain ⟨⟨x₀, hx₀⟩, huniq⟩ := Fintype.card_eq_one_iff.mp hc1
  refine ⟨x₀, funext fun y => ?_, fun x₁ hx₁ => ?_⟩
  · by_cases hy : y = x₀
    · subst hy; simp [basisMap, hx₀]
    · have hy1 : f y ≠ 1 := fun h => hy (congrArg Subtype.val (huniq ⟨y, h⟩))
      have hfy : f y = 0 ∨ f y = 1 := by omega
      simp [basisMap, hy, hfy.resolve_right hy1]
  · have hfx0 : basisMap x₁ x₀ = 1 := hx₁ ▸ hx₀
    by_contra hne
    simp [basisMap, Ne.symm hne] at hfx0

private theorem basisMap_none_inv (k : Equiv.Perm (Fin 2)) (x : Option (Fin 2)) :
    basisMap none (k⁻¹ • x) = basisMap none x := by
  rcases x with _ | x <;> rfl

private theorem basisMap_swap_some (i : Fin 2) :
    IsSameIsomer (Equiv.Perm (Fin 2)) (basisMap (some 0)) (basisMap (some i)) := by
  fin_cases i
  · exact ⟨1, fun x => by simp⟩
  · refine ⟨Equiv.swap 0 1, fun x => ?_⟩
    rcases x with _ | x
    · rfl
    · fin_cases x <;> rfl

private theorem basisMap_not_isSameIsomer_none (i : Fin 2) :
    ¬IsSameIsomer (Equiv.Perm (Fin 2)) (basisMap none) (basisMap (some i)) := by
  rintro ⟨g, hg⟩
  have h := hg none
  have hsm : g⁻¹ • (none : Option (Fin 2)) = none := rfl
  rw [hsm] at h
  simp [basisMap] at h

private theorem basisMap_some_not_fixed (i : Fin 2) :
    ¬∀ x, basisMap (some i) ((Equiv.swap (0 : Fin 2) 1)⁻¹ • x) =
      basisMap (some i) x := by
  intro h
  have h0 := h (some 0)
  fin_cases i <;> simp [basisMap] at h0

private theorem not_isConj_top_bot :
    ¬IsConjugateTo (fun x : Equiv.Perm (Fin 2) => x ∈ (⊤ : Subgroup _))
      (⊥ : Subgroup _) := by
  rintro ⟨g, hg⟩
  have hx := (hg (Equiv.swap 0 1)).mp trivial
  rw [Subgroup.mem_bot] at hx
  have h1 : Equiv.swap (0 : Fin 2) 1 = 1 := by
    calc Equiv.swap (0 : Fin 2) 1
        = g⁻¹ * (g * Equiv.swap 0 1 * g⁻¹) * g := by group
      _ = 1 := by rw [hx]; group
  exact absurd h1 (by decide)

private theorem not_isConj_bot_top :
    ¬IsConjugateTo (fun x : Equiv.Perm (Fin 2) => x = 1) (⊤ : Subgroup _) := by
  rintro ⟨g, hg⟩
  have h1 := (hg (Equiv.swap 0 1)).mpr trivial
  exact absurd h1 (by decide)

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
    let coeff : Fin 2 → ℚ := fun i =>
      (∏ᶠ α, ∏ᶠ o : MulAction.orbitRel.Quotient (s2Subgroups i)
          (Equiv.Perm (Fin 2) ⧸ s2Subgroups (typ α)),
        MvPolynomial.psum (Fin 2) ℚ (Nat.card o.orbit)).coeff
          (Finsupp.equivFunOnFinite.symm θ)
    M 0 0 = 2 ∧ M 0 1 = 1 ∧ M 1 0 = 0 ∧ M 1 1 = 1 ∧ 0 < M 0 0 ∧ IsUnit M.det ∧
      F 0 = 3 ∧ F 1 = 1 ∧
      A 0 = 1 ∧ A 1 = 1 ∧
      Nat.card (Isomers (Equiv.Perm (Fin 2)) (Option (Fin 2)) (Fin 2) θ) = 2 ∧
      A 0 + A 1 =
        (Nat.card (Isomers (Equiv.Perm (Fin 2)) (Option (Fin 2)) (Fin 2) θ) : ℚ) ∧
      coeff 0 = 3 ∧ coeff 1 = 1 ∧ coeff 0 = F 0 ∧ coeff 1 = F 1 ∧
      F = Matrix.vecMul A M.transpose ∧ A = Matrix.vecMul F M.transpose⁻¹ := by
  intro typ M θ F A coeff
  have hmono : Monotone (fun j => Nat.card (s2Subgroups j)) := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact le_rfl
    · dsimp only
      exact Nat.card_le_card_of_injective (fun x => ⟨x.1, by simp [s2Subgroups]⟩)
        fun _ _ h => Subtype.ext (Subtype.mk.inj h)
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
  obtain ⟨_, h1, h2, hrest⟩ := fujita_usci (Equiv.Perm (Fin 2)) (Option (Fin 2)) (Fin 2) 1
    s2Subgroups s2Subgroups_uniq hmono rfl rfl typ htyp
  obtain ⟨hpol, hvec, hinv, hsum⟩ := hrest θ
  -- Mark row 0: `(2, 1)`, computed independently from the definitions.
  have hM00 : M 0 0 = 2 := by
    let e00 : {y : Equiv.Perm (Fin 2) ⧸ s2Subgroups 0 //
        ∀ k ∈ s2Subgroups 0, k • y = y} ≃ Equiv.Perm (Fin 2) :=
      { toFun := fun ⟨y, _⟩ => Quotient.liftOn' y id fun a b h => by
          rw [QuotientGroup.leftRel_apply] at h
          simp only [s2Subgroups, ↓reduceIte, Subgroup.mem_bot] at h
          exact inv_mul_eq_one.mp h
        invFun := fun g => ⟨QuotientGroup.mk g, fun k hk => by
          simp only [s2Subgroups, ↓reduceIte, Subgroup.mem_bot] at hk
          subst hk; simp⟩
        left_inv := fun ⟨y, _⟩ => Subtype.ext <| by
          induction y using Quotient.inductionOn'; rfl
        right_inv := fun _ => rfl }
    dsimp only [M, Matrix.of_apply]
    rw [Nat.card_congr e00, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    norm_num
  have hM01 : M 0 1 = 1 := by
    let e01 : {y : Equiv.Perm (Fin 2) ⧸ s2Subgroups 1 //
        ∀ k ∈ s2Subgroups 0, k • y = y} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨(1 : Equiv.Perm (Fin 2)), fun k hk => by
          simp only [s2Subgroups, ↓reduceIte, Subgroup.mem_bot] at hk
          subst hk; simp⟩
        left_inv := fun ⟨y, _⟩ => Subtype.ext <| by
          induction y using Quotient.inductionOn'
          rw [Quotient.eq'', QuotientGroup.leftRel_apply]
          simp [s2Subgroups]
        right_inv := fun _ => rfl }
    dsimp only [M, Matrix.of_apply]
    rw [Nat.card_congr e01, Nat.card_unique]
    norm_num
  -- Mark row 1: `(0, 1)`, computed independently from the definitions.
  have hM10 : M 1 0 = 0 := by
    have hem : IsEmpty {y : Equiv.Perm (Fin 2) ⧸ s2Subgroups 0 //
        ∀ k ∈ s2Subgroups 1, k • y = y} := ⟨fun ⟨y, hy⟩ => by
      induction y using Quotient.inductionOn' with | h g =>
      have hswap := hy (Equiv.swap 0 1) (by simp [s2Subgroups])
      change (Equiv.swap 0 1 • (g : Equiv.Perm (Fin 2) ⧸ s2Subgroups 0)) = _ at hswap
      rw [MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq] at hswap
      simp only [s2Subgroups, ↓reduceIte, Subgroup.mem_bot] at hswap
      have hs : Equiv.swap (0 : Fin 2) 1 = 1 :=
        mul_right_cancel (inv_mul_eq_one.mp hswap)
      exact absurd hs (by decide)⟩
    let instEm : Fintype {y : Equiv.Perm (Fin 2) ⧸ s2Subgroups 0 //
        ∀ k ∈ s2Subgroups 1, k • y = y} := Fintype.ofFinite _
    dsimp only [M, Matrix.of_apply]
    rw [@Nat.card_eq_fintype_card _ instEm, @Fintype.card_eq_zero _ instEm hem]
    norm_num
  have hM11 : M 1 1 = 1 := by
    let e11 : {y : Equiv.Perm (Fin 2) ⧸ s2Subgroups 1 //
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
    rw [Nat.card_congr e11, Nat.card_unique]
    norm_num
  -- Fixed-map counts `(3, 1)`, computed independently from `contentMaps`.
  have hF0 : F 0 = 3 := by
    let eF0 : {f : Option (Fin 2) → Fin 2 // f ∈ contentMaps (Option (Fin 2)) (Fin 2) θ ∧
        ∀ k ∈ s2Subgroups 0, ∀ x, f (k⁻¹ • x) = f x} ≃ Option (Fin 2) :=
      { toFun := fun f => Classical.choose (contentMaps_eq_basisMap f.2.1).exists
        invFun := fun x₀ => ⟨basisMap x₀, basisMap_mem x₀, fun k hk x => by
          simp only [s2Subgroups, ↓reduceIte, Subgroup.mem_bot] at hk
          subst hk; simp⟩
        left_inv := fun ⟨f, hf, _⟩ => Subtype.ext
          (Classical.choose_spec (contentMaps_eq_basisMap hf).exists).symm
        right_inv := fun x₀ =>
          (contentMaps_eq_basisMap (basisMap_mem x₀)).unique
            (Classical.choose_spec (contentMaps_eq_basisMap (basisMap_mem x₀)).exists) rfl }
    dsimp only [F]
    rw [Nat.card_congr eF0, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]
    norm_num
  have hF1 : F 1 = 1 := by
    let eF1 : {f : Option (Fin 2) → Fin 2 // f ∈ contentMaps (Option (Fin 2)) (Fin 2) θ ∧
        ∀ k ∈ s2Subgroups 1, ∀ x, f (k⁻¹ • x) = f x} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨basisMap none, basisMap_mem none,
          fun k _ x => basisMap_none_inv k x⟩
        left_inv := fun ⟨f, hf_mem, hf_inv⟩ => Subtype.ext <| by
          obtain ⟨x₀, hx₀, _⟩ := contentMaps_eq_basisMap hf_mem
          subst hx₀
          rcases x₀ with _ | i
          · rfl
          · exact absurd (hf_inv (Equiv.swap 0 1) (by simp [s2Subgroups]))
              (basisMap_some_not_fixed i)
        right_inv := fun _ => rfl }
    dsimp only [F]
    rw [Nat.card_congr eF1, Nat.card_unique]
    norm_num
  -- Orbit counts `(1, 1)` and total isomer count `2`, computed independently of `F = A Mᵀ`.
  let fNone : contentMaps (Option (Fin 2)) (Fin 2) θ := ⟨basisMap none, basisMap_mem none⟩
  let fSome0 : contentMaps (Option (Fin 2)) (Fin 2) θ :=
    ⟨basisMap (some 0), basisMap_mem (some 0)⟩
  let oNone : Isomers (Equiv.Perm (Fin 2)) (Option (Fin 2)) (Fin 2) θ := Quot.mk _ fNone
  let oSome : Isomers (Equiv.Perm (Fin 2)) (Option (Fin 2)) (Fin 2) θ := Quot.mk _ fSome0
  have ho_cases : ∀ o : Isomers (Equiv.Perm (Fin 2)) (Option (Fin 2)) (Fin 2) θ,
      o = oNone ∨ o = oSome := by
    intro o
    induction o using Quot.inductionOn with | _ f =>
    obtain ⟨x₀, hx₀, _⟩ := contentMaps_eq_basisMap f.2
    rcases x₀ with _ | i
    · left; exact congrArg (Quot.mk _) (Subtype.ext hx₀)
    · right
      refine Quot.sound ?_
      change IsSameIsomer (Equiv.Perm (Fin 2)) f.1 (basisMap (some 0))
      rw [hx₀]
      obtain ⟨g, hg⟩ := basisMap_swap_some i
      refine ⟨g⁻¹, fun x => ?_⟩
      have h1 := hg (g • x)
      simpa [smul_smul] using h1.symm
  have ho_ne : oNone ≠ oSome := by
    intro heq
    let tag : Isomers (Equiv.Perm (Fin 2)) (Option (Fin 2)) (Fin 2) θ → Bool :=
      Quot.lift (fun f => decide (f.1 none = 1)) fun a b ⟨g, hg⟩ => by
        have h := hg none
        change b.1 none = a.1 (g⁻¹ • none) at h
        have hsm : g⁻¹ • (none : Option (Fin 2)) = none := rfl
        rw [hsm] at h
        rw [h]
    have htag := congrArg tag heq
    simp [oNone, oSome, fNone, fSome0, tag, basisMap] at htag
  have hstab_none : ∀ g, (∀ x, basisMap none (g⁻¹ • x) = basisMap none x) ↔
      g ∈ s2Subgroups 1 := fun g =>
    ⟨fun _ => by simp [s2Subgroups], fun _ x => basisMap_none_inv g x⟩
  have hstab_some0 : ∀ g, (∀ x, basisMap (some 0) (g⁻¹ • x) = basisMap (some 0) x) ↔
      g ∈ s2Subgroups 0 := fun g => by
    simp only [s2Subgroups, ↓reduceIte, Subgroup.mem_bot]
    rcases perm_fin2_cases g with rfl | rfl
    · exact ⟨fun _ => rfl, fun _ x => by simp⟩
    · exact ⟨fun h => absurd h (basisMap_some_not_fixed 0), fun h => absurd h (by decide)⟩
  have hnot_conj_0 : ∀ {f : contentMaps (Option (Fin 2)) (Fin 2) θ},
      Quot.mk _ f = oNone →
      ¬IsConjugateTo (fun g => ∀ x,
        (f : Option (Fin 2) → Fin 2) (g⁻¹ • x) = (f : Option (Fin 2) → Fin 2) x)
        (s2Subgroups 0) := by
    intro f hf hc
    have hne : f.1 none = 1 := by
      have := congrArg (Quot.lift (fun f' : contentMaps (Option (Fin 2)) (Fin 2) θ =>
        f'.1 none) fun a b ⟨g, hg⟩ => by
          have h := hg none
          have hsm : g⁻¹ • (none : Option (Fin 2)) = none := rfl
          rw [hsm] at h; exact h.symm) hf
      simpa [oNone, fNone, basisMap] using this
    obtain ⟨x₀, hx₀, _⟩ := contentMaps_eq_basisMap f.2
    rcases x₀ with _ | i
    · rcases hc with ⟨g, hg⟩
      refine not_isConj_top_bot ⟨g, fun x => ?_⟩
      exact ⟨fun _ => (hg x).mp fun y => by rw [hx₀]; exact basisMap_none_inv x y,
        fun _ => trivial⟩
    · simp [hx₀, basisMap] at hne
  have hnot_conj_1 : ∀ {f : contentMaps (Option (Fin 2)) (Fin 2) θ},
      Quot.mk _ f = oSome →
      ¬IsConjugateTo (fun g => ∀ x, (f : Option (Fin 2) → Fin 2) (g⁻¹ • x) =
        (f : Option (Fin 2) → Fin 2) x) (s2Subgroups 1) := by
    intro f hf hc
    have hne : f.1 none = 0 := by
      have := congrArg (Quot.lift (fun f' : contentMaps (Option (Fin 2)) (Fin 2) θ =>
        f'.1 none) fun a b ⟨g, hg⟩ => by
          have h := hg none
          have hsm : g⁻¹ • (none : Option (Fin 2)) = none := rfl
          rw [hsm] at h; exact h.symm) hf
      simpa [oSome, fSome0, basisMap] using this
    obtain ⟨x₀, hx₀, _⟩ := contentMaps_eq_basisMap f.2
    rcases x₀ with _ | i
    · simp [hx₀, basisMap] at hne
    · rcases hc with ⟨g, hg⟩
      have hswap := (hg (Equiv.swap 0 1)).mpr (by simp [s2Subgroups])
      have hinv : (g * Equiv.swap 0 1 * g⁻¹) ∈ s2Subgroups 1 := by simp [s2Subgroups]
      have h1 : ∀ x, basisMap (some i) ((Equiv.swap (0 : Fin 2) 1)⁻¹ • x) =
          basisMap (some i) x := by
        intro x; rw [← hx₀]; exact hswap x
      exact basisMap_some_not_fixed i h1
  have hA0 : A 0 = 1 := by
    let eA0 : {o : Isomers (Equiv.Perm (Fin 2)) (Option (Fin 2)) (Fin 2) θ //
        ∃ f, Quot.mk _ f = o ∧ IsConjugateTo
          (fun g => ∀ x, (f : Option (Fin 2) → Fin 2) (g⁻¹ • x) =
            (f : Option (Fin 2) → Fin 2) x) (s2Subgroups 0)} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨oSome, fSome0, rfl, 1, fun g => by
        rw [inv_one, one_mul, mul_one]; exact hstab_some0 g⟩
      left_inv := fun ⟨o, f, hf, hc⟩ => Subtype.ext <| by
        rcases ho_cases o with rfl | rfl
        · exact absurd hc (hnot_conj_0 hf)
        · rfl
      right_inv := fun _ => rfl }
    dsimp only [A]
    rw [Nat.card_congr eA0, Nat.card_unique]
    norm_num
  have hA1 : A 1 = 1 := by
    let eA1 : {o : Isomers (Equiv.Perm (Fin 2)) (Option (Fin 2)) (Fin 2) θ //
        ∃ f, Quot.mk _ f = o ∧ IsConjugateTo
          (fun g => ∀ x, (f : Option (Fin 2) → Fin 2) (g⁻¹ • x) =
            (f : Option (Fin 2) → Fin 2) x) (s2Subgroups 1)} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨oNone, fNone, rfl, 1, fun g => by
          rw [inv_one, one_mul, mul_one]; exact hstab_none g⟩
        left_inv := fun ⟨o, f, hf, hc⟩ => Subtype.ext <| by
          rcases ho_cases o with rfl | rfl
          · rfl
          · exact absurd hc (hnot_conj_1 hf)
        right_inv := fun _ => rfl }
    dsimp only [A]
    rw [Nat.card_congr eA1, Nat.card_unique]
    norm_num
  have hIsoCard :
      Nat.card (Isomers (Equiv.Perm (Fin 2)) (Option (Fin 2)) (Fin 2) θ) = 2 := by
    let eIso : Isomers (Equiv.Perm (Fin 2)) (Option (Fin 2)) (Fin 2) θ ≃ Bool :=
      { toFun := Quot.lift (fun f => decide (f.1 none = 1)) fun a b ⟨g, hg⟩ => by
          have h := hg none
          have hsm : g⁻¹ • (none : Option (Fin 2)) = none := rfl
          rw [hsm] at h; rw [h]
        invFun := fun b => if b then oNone else oSome
        left_inv := fun o => by
          rcases ho_cases o with rfl | rfl
          · simp [oNone, fNone, basisMap]
          · simp [oSome, fSome0, basisMap]
        right_inv := fun b => by
          cases b <;> simp [oNone, oSome, fNone, fSome0, basisMap] }
    rw [Nat.card_congr eIso, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hsum2 : A 0 + A 1 =
      (Nat.card (Isomers (Equiv.Perm (Fin 2)) (Option (Fin 2)) (Fin 2) θ) : ℚ) := by
    change ∑ j : Fin 2, A j = _ at hsum
    rw [Fin.sum_univ_two] at hsum
    exact hsum
  refine ⟨hM00, hM01, hM10, hM11, h1 0, h2, hF0, hF1, hA0, hA1, hIsoCard, hsum2,
    (hpol 0).symm.trans hF0, (hpol 1).symm.trans hF1, (hpol 0).symm, (hpol 1).symm, hvec, hinv⟩

end DomainsTest.Chemistry.EnumerationTopology
