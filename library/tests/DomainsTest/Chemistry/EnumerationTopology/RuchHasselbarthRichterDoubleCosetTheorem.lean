/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.EnumerationTopology.RuchHasselbarthRichterDoubleCosetTheorem

@[expose] public section

namespace DomainsTest.Chemistry.EnumerationTopology

open Domains.Chemistry.EnumerationTopology
open WantedExt.Chemistry.EnumerationTopology

example :
    Nat.card (Quot (doubleCosetRel (alternatingGroup (Fin 4)) (id : Fin 4 → Fin 4))) = 2 :=
  ruch_hasselbarth_richter_double_coset.2

example :
    Nat.card (Isomers (alternatingGroup (Fin 4)) (Fin 4) (Fin 4) (fun _ => 1)) = 2 := by
  have hf₀ : (id : Fin 4 → Fin 4) ∈ contentMaps (Fin 4) (Fin 4) (fun _ => 1) := by
    intro j
    let e : {x : Fin 4 // x = j} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨j, rfl⟩
        left_inv := fun ⟨x, hx⟩ => Subtype.ext hx.symm
        right_inv := fun _ => rfl }
    exact (Nat.card_congr e).trans Nat.card_unique
  obtain ⟨_, _, _, _, ⟨e, _⟩, _⟩ :=
    ruch_hasselbarth_richter_double_coset.1 4 4 (fun _ => 1)
      (alternatingGroup (Fin 4)) id (by decide) (fun _ => Nat.zero_lt_one) (by decide) hf₀
  exact (Nat.card_congr e.symm).trans ruch_hasselbarth_richter_double_coset.2

example (π : Equiv.Perm (Fin 4)) :
    Nat.card {π' // doubleCosetRel (alternatingGroup (Fin 4)) (id : Fin 4 → Fin 4) π π'} *
        Nat.card {g // g ∈ alternatingGroup (Fin 4) ∧
          InYoung (id : Fin 4 → Fin 4) (π⁻¹ * g * π)} =
      Nat.card (alternatingGroup (Fin 4)) *
        Nat.card {σ // InYoung (id : Fin 4 → Fin 4) σ} := by
  have hf₀ : (id : Fin 4 → Fin 4) ∈ contentMaps (Fin 4) (Fin 4) (fun _ => 1) := by
    intro j
    let e : {x : Fin 4 // x = j} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨j, rfl⟩
        left_inv := fun ⟨x, hx⟩ => Subtype.ext hx.symm
        right_inv := fun _ => rfl }
    exact (Nat.card_congr e).trans Nat.card_unique
  obtain ⟨_, _, _, _, _, _, hsz, _⟩ :=
    ruch_hasselbarth_richter_double_coset.1 4 4 (fun _ => 1)
      (alternatingGroup (Fin 4)) id (by decide) (fun _ => Nat.zero_lt_one) (by decide) hf₀
  exact hsz π

example :
    ∃ (G : Subgroup (Equiv.Perm (Fin 3))) (f₀ : Fin 3 → Fin 2),
      f₀ ∈ contentMaps (Fin 3) (Fin 2) (fun j => if j = 0 then 2 else 1) ∧
      (Nat.card (Quot (doubleCosetRel G f₀)) : ℚ) =
        ((Nat.card G : ℚ)⁻¹ •
          ∑ᶠ g ∈ G, MvPolynomial.psumPart (Fin 2) ℚ g.partition).coeff
            (Finsupp.equivFunOnFinite.symm fun j => if j = 0 then 2 else 1) := by
  let f₀ : Fin 3 → Fin 2 := fun i => if i.1 < 2 then 0 else 1
  have hf₀ : f₀ ∈ contentMaps (Fin 3) (Fin 2) (fun j => if j = 0 then 2 else 1) := by
    intro j
    fin_cases j
    · change Nat.card {x : Fin 3 // f₀ x = 0} = 2
      rw [Nat.card_eq_fintype_card]
      decide
    · change Nat.card {x : Fin 3 // f₀ x = 1} = 1
      rw [Nat.card_eq_fintype_card]
      decide
  obtain ⟨_, _, _, _, _, _, _, _, hpolya⟩ :=
    ruch_hasselbarth_richter_double_coset.1 3 2 (fun j => if j = 0 then 2 else 1) ⊤ f₀
      (by decide) (fun j => by fin_cases j <;> decide) (by decide) hf₀
  exact ⟨⊤, f₀, hf₀, hpolya⟩

example :
    Nat.card (Quot (doubleCosetRel (⊤ : Subgroup (Equiv.Perm (Fin 3)))
      (fun i : Fin 3 => if i.1 < 2 then (0 : Fin 2) else 1))) = 1 := by
  let f₀ : Fin 3 → Fin 2 := fun i => if i.1 < 2 then 0 else 1
  let e : Quot (doubleCosetRel (⊤ : Subgroup (Equiv.Perm (Fin 3))) f₀) ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => Quot.mk _ 1
      left_inv := fun q => Quot.inductionOn q fun π => Quot.sound
        ⟨π * 1⁻¹, Subgroup.mem_top _, 1, rfl, by group⟩
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans Nat.card_unique

end DomainsTest.Chemistry.EnumerationTopology
