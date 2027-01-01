/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.JuschenkoMonod.BoundedOrbits
public import MathlibExt.GroupTheory.JuschenkoMonod.OrbitPatterns
import Mathlib.Data.Int.Interval

/-! # Local finiteness of almost-half-line stabilizers

A repeated displacement pattern transports an invariant cut to a translated invariant cut.
Two such cuts confine the orbit of each integer in an interval of uniformly bounded size.
-/

public section

namespace MathlibExt.GroupTheory.JuschenkoMonod

open Set
open scoped symmDiff

variable {G : Type*} [Group G]

private def cutStab (ρ : G →* Equiv.Perm ℤ) (S : Set ℤ) (s : ℤ) : Subgroup G where
  carrier := {g | ∀ z, ρ g z - s ∈ S ↔ z - s ∈ S}
  one_mem' := by simp
  mul_mem' := by
    intro f g hf hg z
    simpa only [map_mul, Equiv.Perm.mul_apply] using (hf (ρ g z)).trans (hg z)
  inv_mem' := by
    intro g hg z
    rw [map_inv]
    change (ρ g).symm z - s ∈ S ↔ z - s ∈ S
    simpa only [Equiv.apply_symm_apply] using (hg ((ρ g).symm z)).symm

private theorem copied_cut {S : Set ℤ} {C B : ℕ} (low : ∀ z < -(C : ℤ), z ∉ S)
    (high : ∀ z > (C : ℤ), z ∈ S) (g : Equiv.Perm ℤ) (bd : ∀ z, (g z - z).natAbs ≤ B)
    (stab : ∀ z, g z ∈ S ↔ z ∈ S) {s : ℤ}
    (rep : ∀ j ∈ Finset.Icc (-(C : ℤ) - B) (C + B : ℤ), g (s + j) = s + g j) {z : ℤ} :
    g z - s ∈ S ↔ z - s ∈ S := by
  have h := bd z
  by_cases hl : z - s < -(C : ℤ) - B
  · exact iff_of_false (low _ (by omega)) (low _ (by omega))
  by_cases hh : (C : ℤ) + B < z - s
  · exact iff_of_true (high _ (by omega)) (high _ (by omega))
  have hrep := rep (z - s) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [show s + (z - s) = z by omega] at hrep
  rw [show g z - s = g (z - s) by omega]
  exact stab _

private theorem finite_cut_closure (ρ : G →* Equiv.Perm ℤ) (faithful : Function.Injective ρ)
    (K : Finset G) (S : Set ℤ) (C B : ℕ) (low : ∀ z < -(C : ℤ), z ∉ S)
    (high : ∀ z > (C : ℤ), z ∈ S) (bounded : ∀ g ∈ K, ∀ z, (ρ g z - z).natAbs ≤ B)
    (stab : ∀ g ∈ K, ∀ z, ρ g z ∈ S ↔ z ∈ S)
    (repeatPattern : ∀ J : Finset ℤ, ∃ M : ℕ, ∀ n : ℤ, ∃ s : ℤ, n ≤ s ∧ s ≤ n + M ∧
      ∀ g ∈ K, ∀ j ∈ J, ρ g (s + j) = s + ρ g j) : Finite (Subgroup.closure (K : Set G)) := by
  let H := Subgroup.closure (K : Set G)
  let fg : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr (H.fg_iff.mpr ⟨_, rfl, K.finite_toSet⟩)
  obtain ⟨M, hM⟩ := repeatPattern (Finset.Icc (-(C : ℤ) - B) (C + B : ℤ))
  have copies (n : ℤ) : ∃ s : ℤ, n ≤ s ∧ s ≤ n + M ∧ H ≤ cutStab ρ S s := by
    obtain ⟨s, hl, hu, hrep⟩ := hM n
    refine ⟨s, hl, hu, (Subgroup.closure_le _).mpr fun g hg => ?_⟩
    exact fun z => copied_cut low high _ (bounded g hg) (stab g hg) (hrep g hg) (z := z)
  apply finite_of_uniform_displacement (ρ.comp H.subtype) (faithful.comp Subtype.val_injective)
    (M + 2 * C + 1)
  intro g z
  obtain ⟨s, hs, hs', hgs⟩ := copies (z - M - C - 1)
  obtain ⟨t, ht, ht', hgt⟩ := copies (z + C + 1)
  have lower : ρ g.val z - s ∈ S := (hgs g.property z).mpr (high _ (by omega))
  have upper : ρ g.val z - t ∉ S := fun he => low _ (by omega) ((hgt g.property z).mp he)
  have hl : -(C : ℤ) ≤ ρ g.val z - s := by by_contra! he; exact low _ he lower
  have hu : ρ g.val z - t ≤ C := by by_contra! he; exact upper (high _ he)
  change (ρ g.val z - z).natAbs ≤ _
  omega

/-- A finite family of full-group elements preserving a finite modification of the forward
half-line, in the integer coordinates of a Thue–Morse orbit, generates a finite subgroup.

Source: [K. Juschenko and N. Monod, *Cantor systems, piecewise translations and simple
amenable groups* (Lemma 4.1, pp. 785–786)][juschenko-monod2013cantor]. -/
theorem finite_closure_halfLine_stabilizer (p : thueMorseSubshift.carrier) (E : Finset ℤ)
    (K : Finset (fullGroup (restrictedShift thueMorseSubshift 1)))
    (stab : ∀ g ∈ K, ∀ z, let π := orbitHom _ p (thueMorseOrbit_injective p)
      (π g).val z ∈ ((E : Set ℤ) ∆ Ici 0) ↔ z ∈ ((E : Set ℤ) ∆ Ici 0)) :
    Finite (Subgroup.closure (K : Set (fullGroup (restrictedShift thueMorseSubshift 1)))) := by
  classical
  let π := orbitHom _ p (thueMorseOrbit_injective p)
  let ρ := wobblingGroup.subtype.comp π
  let C := E.sup Int.natAbs
  have small (z : ℤ) (hz : z ∈ E) : z.natAbs ≤ C := Finset.le_sup hz
  have bounded (g) : ∃ B : ℕ, ∀ z, (ρ g z - z).natAbs ≤ B := (π g).property
  choose bound hbound using bounded
  apply finite_cut_closure ρ (Subtype.val_injective.comp
    (orbitHom_injective _ _ (thueMorseOrbit_injective p) (thueMorseOrbit_dense p))) K
    ((E : Set ℤ) ∆ Ici 0) C (K.sup bound) _ _ _ stab (orbitHom_repeats p K)
  · intro z hz
    have he : z ∉ E := fun h => by have hs := small z h; omega
    simp [Set.mem_symmDiff, he, show ¬0 ≤ z by omega]
  · intro z hz
    have he : z ∉ E := fun h => by have hs := small z h; omega
    simp [Set.mem_symmDiff, he, show 0 ≤ z by omega]
  · exact fun g hg z => (hbound g z).trans (Finset.le_sup hg)

end MathlibExt.GroupTheory.JuschenkoMonod
