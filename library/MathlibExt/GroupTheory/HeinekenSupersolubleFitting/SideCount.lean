/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.PowerLines

/-!
# Counting central lines in a Sylow-stable family
-/

@[expose] public section

namespace HeinekenWitness.Copies

open Key Select Remak
open Subgroup hiding commutator
variable {G : Type*} [Group G]

/-- A quotient family with stable copies satisfies the atom conditions over its own center. -/
theorem family_atoms {S Q : Subgroup G} (d : Family S Q) :
    Atoms S (innerCenter S) Q (Fin d.n) d.W :=
  ⟨d.iso, d.norm, copy_center d, fun _ _ => copy_cross d, d.span, le_rfl⟩

/-- The embedded derived center of a key subgroup is elementary of exponent dividing eleven. -/
theorem side_elementary (A : Subgroup G) (h : Member A) : Elementary (innerCenter (der A)) := by
  rw [← map_inside A.subtype A.subtype_injective (Key.R A)]
  exact elem_map (derived_center_elementary h) _

/-- For any Sylow-stable coordinate family on a normal key factor, the size and generation bounds
for the derived center use the arity of that family. -/
theorem side_count [Finite G] (A : Subgroup G) (h : Member A) {Q : Subgroup G} (d :
    Family (der A) Q) :
    Nat.card (innerCenter (der A)) = Nat.card (cen A) * 11 ^ d.n ∧
      innerCenter (der A) ≤ cen A ⊔ powers (der A) := by
  obtain ⟨c⟩ := key_chart h
  let F := (MonoidHom.ofInjective c.inj).trans (MulEquiv.subgroupCongr c.image)
  obtain ⟨f, hs, hk, _⟩ := quotient_coords A F
  have hd := card_ker_mul_card_of_surjective d.sur
  have hf := card_ker_mul_card_of_surjective hs
  rw [hk] at hf; rw [d.ker] at hd
  have eqc : Nat.card (V (Fin c.n)) = Nat.card (V (Fin d.n)) :=
    Nat.eq_of_mul_eq_mul_left Nat.card_pos (hf.trans hd.symm)
  have hr : Nat.card (bar A) = Nat.card PQ ^ d.n :=
    (Nat.card_congr F.toEquiv).symm.trans (eqc.trans (by simp [V]))
  obtain ⟨n, hn, hsize, hgen⟩ := key_center_count h
  have nt : Nontrivial PQ := by
    by_contra! htriv
    exact not_all_central (fun x _ => (Subsingleton.elim (1:PQ) x) ▸ (center PQ).one_mem)
  have hcard : 1 < Nat.card PQ := Finite.one_lt_card_iff_nontrivial.mpr nt
  obtain rfl : n = d.n := Nat.pow_right_injective hcard (hn.symm.trans hr)
  have hz : (J A).map A.subtype = innerCenter (der A) := map_inside _ A.subtype_injective _
  constructor
  · rw [← hz, card_map_of_injective A.subtype_injective, cen,
      card_map_of_injective A.subtype_injective]; exact hsize
  · have hm := map_mono (f := A.subtype) hgen
    rwa [hz, Subgroup.map_sup, powers_map] at hm

end HeinekenWitness.Copies
