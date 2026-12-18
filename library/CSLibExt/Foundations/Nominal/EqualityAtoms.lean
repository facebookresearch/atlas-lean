/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Nominal.Basic
public import CSLibExt.Foundations.Nominal.OrbitFinite
public import Mathlib.Algebra.Group.Action.Option
public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Algebra.Group.Action.Sum
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.GroupAction.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lattice

/-!
# Equality atoms, full permutation actions, and orbit bounds

This module extends `CSLibExt.Foundations.Nominal.Basic` and
`CSLibExt.Foundations.Nominal.OrbitFinite` to full automorphism actions of equality atoms
(`Equiv.Perm Atom`) and their expansions by finitely many constants
(`fixingSubgroup (Equiv.Perm Atom) (C : Set Atom)`).

## Main definitions

* `Cslib.Nominal.FixingPerm Atom C`: the subgroup of permutations of `Atom` fixing a finite set
  `C` of constants pointwise.
* `Cslib.Nominal.PermNominalSet Atom X`: an `Equiv.Perm Atom`-set in which every element has a
  finite support.
* `Cslib.Nominal.permSupp x`: the least finite support of `x` under `Equiv.Perm Atom`, equal to
  `Cslib.Nominal.supp x` for the restricted `FinPerm Atom`-action.
* `Cslib.Nominal.suppOver C x`: the least finite support of `x` over the expansion of equality
  atoms by constants `C`, namely `permSupp x \ C`.
* `Cslib.Nominal.HasAtMostOrbits G K l`: a set `K` covered by the `G`-orbits of at most `l`
  representatives.

## Main results

* `exists_finPerm_fixing_of_injOn`: every injection on a finite subset disjoint from `C` into
  the complement of `C` extends to a finitely supported permutation fixing `C` pointwise.
* `supports_perm_iff_supports_finPerm`: for an element with some finite `Equiv.Perm Atom`-support,
  `Equiv.Perm Atom`-supports coincide with `FinPerm Atom`-supports.
* `orbitFinite_iff_exists_hasAtMostOrbits`: for an equivariant set, `OrbitFinite` holds iff the
  set has finitely many orbits.
* `hasAtMostOrbits_add_constants`: Lemma 2 of Klin, Lasota, and Toruńczyk (FoSSaCS 2021): adding
  a finite set `T` of constants multiplies the number of orbits of an orbit-finite family of
  dimension at most `d` by at most `(|T| + 1)^d`.
* `hasAtMostOrbits_fin_option`: equality atoms are oligomorphic on partial register tuples
  `Fin r → Option Atom`.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Section 5 and Lemma 2.
-/

@[expose] public section

namespace Cslib.Nominal

open scoped Pointwise

/-! ### Extending finite injections to finitely supported permutations -/

section Extension

variable {Atom : Type*}

/-- The subgroup of permutations of `Atom` fixing a finite set `C` of constants pointwise. -/
abbrev FixingPerm (Atom : Type*) (C : Finset Atom) : Type _ :=
  fixingSubgroup (Equiv.Perm Atom) (C : Set Atom)

/-- Membership in `FixingPerm Atom C` unfolded to pointwise fixation of `C`. -/
theorem mem_fixingPerm_iff {C : Finset Atom} {π : Equiv.Perm Atom} :
    π ∈ fixingSubgroup (Equiv.Perm Atom) (C : Set Atom) ↔ ∀ c ∈ C, π c = c := by
  rw [mem_fixingSubgroup_iff]
  rfl

/-- Applying an element of `FixingPerm Atom C` to a constant fixes it. -/
@[simp]
theorem fixingPerm_apply_of_mem {C : Finset Atom} (π : FixingPerm Atom C) {c : Atom} (hc : c ∈ C) :
    π.1 c = c :=
  (mem_fixingPerm_iff.mp π.2) c hc

/-- A permutation in `FixingPerm Atom C` maps `C` into `C` and its complement into its
complement. -/
theorem fixingPerm_mem_iff {C : Finset Atom} (π : FixingPerm Atom C) (a : Atom) :
    π.1 a ∈ C ↔ a ∈ C := by
  constructor
  · intro h
    have hfix := fixingPerm_apply_of_mem π h
    exact π.1.injective hfix ▸ h
  · intro h
    rw [fixingPerm_apply_of_mem π h]
    exact h

variable [DecidableEq Atom]

/-- Every injection from a finite set `A` (disjoint from `C`) into `Cᶜ` extends to a finitely
supported permutation fixing `C` pointwise. -/
theorem exists_finPerm_fixing_of_injOn {C A : Finset Atom} {f : Atom → Atom}
    (hAC : Disjoint A C) (hf_inj : Set.InjOn f (A : Set Atom))
    (hf_disj : ∀ a ∈ A, f a ∉ C) :
    ∃ π : FinPerm Atom, (∀ c ∈ C, π • c = c) ∧ (∀ a ∈ A, π • a = f a) := by
  classical
  let B : Finset Atom := A.image f
  let U : Finset Atom := A ∪ B
  have hBcard : B.card = A.card := Finset.card_image_of_injOn hf_inj
  have hcard : (U \ A).card = (U \ B).card := by
    rw [Finset.card_sdiff_of_subset Finset.subset_union_left,
      Finset.card_sdiff_of_subset Finset.subset_union_right, hBcard]
  have hequiv : Nonempty (↥(U \ A) ≃ ↥(U \ B)) :=
    ⟨Fintype.equivOfCardEq (by simp [hcard])⟩
  obtain ⟨e⟩ := hequiv
  let gU : ↥U → ↥U := fun x =>
    if hxA : x.1 ∈ A then
      ⟨f x.1, Finset.mem_union_right _ (Finset.mem_image_of_mem f hxA)⟩
    else
      ⟨(e ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hxA⟩⟩).1,
        (Finset.mem_sdiff.mp (e ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hxA⟩⟩).2).1⟩
  have hgU_inj : Function.Injective gU := by
    intro x y hxy
    have hval : (gU x).1 = (gU y).1 := congrArg Subtype.val hxy
    dsimp only [gU] at hval
    by_cases hxA : x.1 ∈ A <;> by_cases hyA : y.1 ∈ A
    · simp only [hxA, hyA, ↓reduceDIte] at hval
      exact Subtype.ext (hf_inj hxA hyA hval)
    · simp only [hxA, hyA, ↓reduceDIte] at hval
      exfalso
      have hmemB : (e ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hyA⟩⟩).1 ∈ B := by
        rw [← hval]
        exact Finset.mem_image_of_mem f hxA
      exact (Finset.mem_sdiff.mp (e ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hyA⟩⟩).2).2 hmemB
    · simp only [hxA, hyA, ↓reduceDIte] at hval
      exfalso
      have hmemB : (e ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hxA⟩⟩).1 ∈ B := by
        rw [hval]
        exact Finset.mem_image_of_mem f hyA
      exact (Finset.mem_sdiff.mp (e ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hxA⟩⟩).2).2 hmemB
    · simp only [hxA, hyA, ↓reduceDIte] at hval
      have hsub : e ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hxA⟩⟩ =
          e ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hyA⟩⟩ := Subtype.ext hval
      have hin := e.injective hsub
      exact Subtype.ext (congrArg (fun z : ↥(U \ A) => z.1) hin)
  let σU : Equiv.Perm ↥U := Equiv.ofBijective gU ((Finite.injective_iff_bijective).mp hgU_inj)
  let σ : Equiv.Perm Atom := Equiv.Perm.ofSubtype σU
  have hσ_mem : σ ∈ finPermSubgroup Atom := by
    refine ⟨U, fun a ha => ?_⟩
    exact Equiv.Perm.ofSubtype_apply_of_not_mem σU ha
  refine ⟨⟨σ, hσ_mem⟩, ?_, ?_⟩
  · intro c hc
    change σ c = c
    apply Equiv.Perm.ofSubtype_apply_of_not_mem σU
    intro hcU
    rcases Finset.mem_union.mp hcU with hcA | hcB
    · exact Finset.disjoint_left.mp hAC hcA hc
    · obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hcB
      exact hf_disj a haA hc
  · intro a ha
    change σ a = f a
    have haU : a ∈ U := Finset.mem_union_left _ ha
    rw [Equiv.Perm.ofSubtype_apply_of_mem σU haU]
    change (gU ⟨a, haU⟩).1 = f a
    simp only [gU, ha, ↓reduceDIte]

/-- Every finite set `A` disjoint from `C` can be moved off any finite forbidden set `S` by a
finitely supported permutation fixing `C` pointwise. -/
theorem exists_finPerm_fixing_disjoint [Infinite Atom] (C A S : Finset Atom)
    (hAC : Disjoint A C) :
    ∃ π : FinPerm Atom, (∀ c ∈ C, π • c = c) ∧ Disjoint (A.image (π • ·)) S := by
  classical
  have hinf : ((C ∪ S : Finset Atom) : Set Atom)ᶜ.Infinite :=
    (Finset.finite_toSet (C ∪ S)).infinite_compl
  obtain ⟨B, hBsub, hBcard⟩ := hinf.exists_subset_card_eq A.card
  obtain ⟨e⟩ := (⟨Fintype.equivOfCardEq (by simp [hBcard])⟩ : Nonempty (↥A ≃ ↥B))
  let f : Atom → Atom := fun a => if ha : a ∈ A then (e ⟨a, ha⟩).1 else a
  have hf_inj : Set.InjOn f (A : Set Atom) := by
    intro a₁ ha₁ a₂ ha₂ hEq
    have ha₁' : a₁ ∈ A := ha₁
    have ha₂' : a₂ ∈ A := ha₂
    simp only [f, ha₁', ha₂', ↓reduceDIte] at hEq
    have := e.injective (Subtype.ext hEq)
    exact congrArg Subtype.val this
  have hf_notCS : ∀ a ∈ A, f a ∉ C ∪ S := by
    intro a ha
    have hmem : f a ∈ B := by
      simp only [f, ha, ↓reduceDIte]
      exact (e ⟨a, ha⟩).2
    exact fun hCS => hBsub hmem (by simpa using hCS)
  obtain ⟨π, hC, hA⟩ := exists_finPerm_fixing_of_injOn hAC hf_inj
    (fun a ha h => hf_notCS a ha (Finset.mem_union_left _ h))
  refine ⟨π, hC, Finset.disjoint_left.mpr ?_⟩
  intro b hb hbS
  obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hb
  rw [hA a haA] at hbS
  exact hf_notCS a haA (Finset.mem_union_right _ hbS)

/-- Every permutation in `Equiv.Perm Atom` agrees on any finite set `A` with a finitely supported
permutation fixing a given finite set `C` pointwise, provided `π` itself fixes `C` pointwise. -/
theorem exists_finPerm_agree_on {C A : Finset Atom} (π : Equiv.Perm Atom)
    (hπC : ∀ c ∈ C, π c = c) :
    ∃ σ : FinPerm Atom, (∀ c ∈ C, σ • c = c) ∧ (∀ a ∈ A, σ • a = π a) := by
  have hdisj : Disjoint (A \ C) C := Finset.sdiff_disjoint
  have hinj : Set.InjOn π ((A \ C : Finset Atom) : Set Atom) := fun _ _ _ _ h => π.injective h
  have hnotC : ∀ a ∈ A \ C, π a ∉ C := by
    intro a ha hmem
    have haNotC : a ∉ C := (Finset.mem_sdiff.mp ha).2
    have hfix : π (π a) = π a := hπC (π a) hmem
    exact haNotC (π.injective hfix ▸ hmem)
  obtain ⟨σ, hσC, hσA⟩ := exists_finPerm_fixing_of_injOn hdisj hinj hnotC
  refine ⟨σ, hσC, fun a ha => ?_⟩
  by_cases haC : a ∈ C
  · rw [hσC a haC, hπC a haC]
  · exact hσA a (Finset.mem_sdiff.mpr ⟨ha, haC⟩)

end Extension

/-! ### Full-permutation nominal sets and least supports -/

section PermNominal

variable {Atom : Type*} [DecidableEq Atom]

/-- A type equipped with an `Equiv.Perm Atom`-action in which every element has a finite support.
Unlike `NominalSet` (which uses `FinPerm Atom`), this captures actions of the full automorphism
group `Aut(Atom, =)` of equality atoms. -/
class PermNominalSet (Atom : Type*) [DecidableEq Atom] (X : Type*)
    [MulAction (Equiv.Perm Atom) X] : Prop where
  /-- Every element is fixed by all permutations fixing some finite set of atoms pointwise. -/
  finiteSupport : ∀ x : X, ∃ S : Finset Atom, MulAction.Supports (Equiv.Perm Atom) (S : Set Atom) x

/-- For an element with some finite `Equiv.Perm Atom`-support, any finite `FinPerm Atom`-support
is already an `Equiv.Perm Atom`-support. -/
theorem supports_perm_iff_supports_finPerm {X : Type*} [MulAction (Equiv.Perm Atom) X]
    {x : X} (hfin : ∃ S₀ : Finset Atom, MulAction.Supports (Equiv.Perm Atom) (S₀ : Set Atom) x)
    (S : Finset Atom) :
    MulAction.Supports (Equiv.Perm Atom) (S : Set Atom) x ↔ Cslib.Nominal.Supports S x := by
  constructor
  · intro hS π hπ
    exact hS π.1 (fun {a} ha => hπ a ha)
  · intro hS π hπ
    obtain ⟨S₀, hS₀⟩ := hfin
    obtain ⟨σ, hσS, hσS₀⟩ := exists_finPerm_agree_on (C := S) (A := S₀) π (fun c hc => hπ hc)
    have hagree : (σ.1⁻¹ * π) • x = x := by
      apply hS₀
      intro a ha
      change σ.1⁻¹ (π a) = a
      rw [← hσS₀ a ha]
      exact σ.1.symm_apply_apply a
    have hσx : σ • x = x := hS σ hσS
    calc π • x = σ.1 • ((σ.1⁻¹ * π) • x) := by rw [← mul_smul, mul_inv_cancel_left]
      _ = σ.1 • x := by rw [hagree]
      _ = x := hσx

/-- Every `PermNominalSet` restricts to a `NominalSet` for the subgroup `FinPerm Atom`. -/
instance instNominalSetOfPermNominalSet {X : Type*} [MulAction (Equiv.Perm Atom) X]
    [PermNominalSet Atom X] : NominalSet Atom X where
  finiteSupport x := by
    obtain ⟨S, hS⟩ := PermNominalSet.finiteSupport (Atom := Atom) x
    exact ⟨S, (supports_perm_iff_supports_finPerm ⟨S, hS⟩ S).mp hS⟩

/-- Equality atoms themselves form a `PermNominalSet`. -/
instance instPermNominalAtom : PermNominalSet Atom Atom where
  finiteSupport a := ⟨{a}, fun _ h => h (Finset.mem_singleton_self a)⟩

/-- `Option X` is a `PermNominalSet` whenever `X` is. -/
instance instPermNominalOption {X : Type*} [MulAction (Equiv.Perm Atom) X]
    [PermNominalSet Atom X] : PermNominalSet Atom (Option X) where
  finiteSupport
    | none => ⟨∅, fun _ _ => rfl⟩
    | some x => by
        obtain ⟨S, hS⟩ := PermNominalSet.finiteSupport (Atom := Atom) x
        exact ⟨S, fun π hπ => congrArg some (hS π hπ)⟩

/-- Products of `PermNominalSet`s form a `PermNominalSet`. -/
instance instPermNominalProd {X Y : Type*} [MulAction (Equiv.Perm Atom) X]
    [MulAction (Equiv.Perm Atom) Y] [PermNominalSet Atom X] [PermNominalSet Atom Y] :
    PermNominalSet Atom (X × Y) where
  finiteSupport := fun ⟨x, y⟩ => by
    obtain ⟨Sx, hSx⟩ := PermNominalSet.finiteSupport (Atom := Atom) x
    obtain ⟨Sy, hSy⟩ := PermNominalSet.finiteSupport (Atom := Atom) y
    refine ⟨Sx ∪ Sy, fun π hπ => Prod.ext ?_ ?_⟩
    · exact hSx π (fun {a} ha => hπ (Finset.mem_coe.mpr (Finset.mem_union_left _ ha)))
    · exact hSy π (fun {a} ha => hπ (Finset.mem_coe.mpr (Finset.mem_union_right _ ha)))

/-- Disjoint unions of `PermNominalSet`s form a `PermNominalSet`. -/
instance instPermNominalSum {X Y : Type*} [MulAction (Equiv.Perm Atom) X]
    [MulAction (Equiv.Perm Atom) Y] [PermNominalSet Atom X] [PermNominalSet Atom Y] :
    PermNominalSet Atom (X ⊕ Y) where
  finiteSupport
    | .inl x => by
        obtain ⟨S, hS⟩ := PermNominalSet.finiteSupport (Atom := Atom) x
        exact ⟨S, fun π hπ => congrArg Sum.inl (hS π hπ)⟩
    | .inr y => by
        obtain ⟨S, hS⟩ := PermNominalSet.finiteSupport (Atom := Atom) y
        exact ⟨S, fun π hπ => congrArg Sum.inr (hS π hπ)⟩

/-- Finite-domain functions into a `PermNominalSet` form a `PermNominalSet`. -/
instance instPermNominalPi {ι X : Type*} [Finite ι] [MulAction (Equiv.Perm Atom) X]
    [PermNominalSet Atom X] : PermNominalSet Atom (ι → X) where
  finiteSupport f := by
    let _ := Fintype.ofFinite ι
    choose S hS using fun i => PermNominalSet.finiteSupport (Atom := Atom) (f i)
    refine ⟨Finset.univ.biUnion S, fun π hπ => funext fun i => hS i π ?_⟩
    intro a ha
    exact hπ (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ha⟩))

/-- The least finite support of `x` under `Equiv.Perm Atom`, defined as `Cslib.Nominal.supp x`
via the bridge to `FinPerm Atom`. -/
noncomputable def permSupp [Infinite Atom] {X : Type*} [MulAction (Equiv.Perm Atom) X]
    [PermNominalSet Atom X] (x : X) : Finset Atom :=
  Cslib.Nominal.supp (Atom := Atom) x

section SuppProperties

variable [Infinite Atom] {X : Type*} [MulAction (Equiv.Perm Atom) X] [PermNominalSet Atom X]

/-- `permSupp x` supports `x` under all of `Equiv.Perm Atom`. -/
theorem permSupp_supports (x : X) :
    MulAction.Supports (Equiv.Perm Atom) (permSupp (Atom := Atom) x : Set Atom) x :=
  (supports_perm_iff_supports_finPerm (PermNominalSet.finiteSupport x) _).mpr
    (Cslib.Nominal.supp_supports (Atom := Atom) x)

/-- `permSupp x` is contained in every finite `Equiv.Perm Atom`-support of `x`. -/
theorem permSupp_subset {S : Finset Atom} {x : X}
    (hS : MulAction.Supports (Equiv.Perm Atom) (S : Set Atom) x) :
    permSupp (Atom := Atom) x ⊆ S :=
  Cslib.Nominal.supp_subset (Atom := Atom) x
    ((supports_perm_iff_supports_finPerm ⟨S, hS⟩ S).mp hS)

omit [Infinite Atom] [PermNominalSet Atom X] in
/-- A permutation maps a support of `x` to a support of `π • x`. -/
theorem supports_image_perm {S : Finset Atom} {x : X}
    (hS : MulAction.Supports (Equiv.Perm Atom) (S : Set Atom) x) (π : Equiv.Perm Atom) :
    MulAction.Supports (Equiv.Perm Atom) ((S.image π : Finset Atom) : Set Atom) (π • x) := by
  intro σ hσ
  have hτ : (π⁻¹ * σ * π) • x = x := by
    apply hS
    intro a ha
    change π⁻¹ (σ (π a)) = a
    have hmem : π a ∈ (S.image π : Finset Atom) := Finset.mem_image_of_mem π ha
    have hfix : σ (π a) = π a := hσ hmem
    rw [hfix]
    exact π.symm_apply_apply a
  calc σ • (π • x) = π • ((π⁻¹ * σ * π) • x) := by
        rw [← mul_smul, ← mul_smul, mul_assoc, mul_inv_cancel_left]
    _ = π • x := by rw [hτ]

/-- `permSupp` is equivariant under `Equiv.Perm Atom`. -/
theorem permSupp_smul (π : Equiv.Perm Atom) (x : X) :
    permSupp (Atom := Atom) (π • x) = (permSupp (Atom := Atom) x).image π := by
  apply Finset.Subset.antisymm
  · exact permSupp_subset (supports_image_perm (permSupp_supports x) π)
  · have hback : MulAction.Supports (Equiv.Perm Atom)
        (((permSupp (Atom := Atom) (π • x)).image (⇑π⁻¹) : Finset Atom) : Set Atom) x := by
      have h := supports_image_perm (permSupp_supports (Atom := Atom) (π • x)) π⁻¹
      rwa [inv_smul_smul] at h
    have hsub := permSupp_subset hback
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨c, hc, hcb⟩ := Finset.mem_image.mp (hsub hb)
    have : π b = c := by rw [← hcb]; exact π.apply_symm_apply c
    exact this ▸ hc

/-- Two permutations agreeing on `permSupp x` act identically on `x`. -/
theorem smul_eq_of_agree_on_permSupp {x : X} {π σ : Equiv.Perm Atom}
    (h : ∀ a ∈ permSupp (Atom := Atom) x, π a = σ a) : π • x = σ • x := by
  have hτ : (σ⁻¹ * π) • x = x := by
    apply permSupp_supports
    intro a ha
    change σ⁻¹ (π a) = a
    rw [h a ha]
    exact σ.symm_apply_apply a
  calc π • x = σ • ((σ⁻¹ * π) • x) := by rw [← mul_smul, mul_inv_cancel_left]
    _ = σ • x := by rw [hτ]

/-- An element has empty least support iff it is equivariant under `Equiv.Perm Atom`. -/
theorem permSupp_eq_empty_iff (x : X) :
    permSupp (Atom := Atom) x = ∅ ↔ ∀ π : Equiv.Perm Atom, π • x = x := by
  constructor
  · intro h π
    apply permSupp_supports (Atom := Atom) x π
    intro a ha
    rw [h] at ha
    exact absurd ha (Finset.notMem_empty a)
  · intro h
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    have hsub := permSupp_subset (S := ∅) (x := x) (fun π _ => h π)
    exact Finset.notMem_empty a (hsub ha)

/-! ### Least support relative to a finite set of constants -/

/-- The least finite support of `x` over the expansion `Atoms_C` of equality atoms by constants
`C`: removing constants from the global least support yields the least `FixingPerm Atom C`-support.
-/
noncomputable def suppOver (C : Finset Atom) (x : X) : Finset Atom :=
  permSupp (Atom := Atom) x \ C

/-- `suppOver C x` is disjoint from the constants `C`. -/
theorem suppOver_disjoint (C : Finset Atom) (x : X) :
    Disjoint (suppOver (Atom := Atom) C x) C :=
  Finset.sdiff_disjoint

/-- `suppOver C x` supports `x` under `FixingPerm Atom C`. -/
theorem suppOver_supports (C : Finset Atom) (x : X) :
    MulAction.Supports (FixingPerm Atom C) (suppOver (Atom := Atom) C x : Set Atom) x := by
  intro π hπ
  apply permSupp_supports (Atom := Atom) x π.1
  intro a ha
  by_cases haC : a ∈ C
  · exact fixingPerm_apply_of_mem π haC
  · exact hπ (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨ha, haC⟩))

/-- `suppOver C x` is contained in every finite `FixingPerm Atom C`-support of `x`. -/
theorem suppOver_subset {C S : Finset Atom} {x : X}
    (hS : MulAction.Supports (FixingPerm Atom C) (S : Set Atom) x) :
    suppOver (Atom := Atom) C x ⊆ S := by
  have hSC : MulAction.Supports (Equiv.Perm Atom) ((S ∪ C : Finset Atom) : Set Atom) x := by
    intro π hπ
    have hπC : π ∈ fixingSubgroup (Equiv.Perm Atom) (C : Set Atom) :=
      mem_fixingPerm_iff.mpr fun c hc => hπ (Finset.mem_coe.mpr (Finset.mem_union_right _ hc))
    exact hS ⟨π, hπC⟩ (fun {a} ha => hπ (Finset.mem_coe.mpr (Finset.mem_union_left _ ha)))
  have hsub := permSupp_subset hSC
  intro a ha
  have ⟨hap, haC⟩ := Finset.mem_sdiff.mp ha
  rcases Finset.mem_union.mp (hsub hap) with haS | haC'
  · exact haS
  · exact absurd haC' haC

/-- Adding further constants `T` removes `T` from the relative least support. -/
theorem suppOver_union (C T : Finset Atom) (x : X) :
    suppOver (Atom := Atom) (C ∪ T) x = suppOver (Atom := Atom) C x \ T := by
  ext a
  simp only [suppOver, Finset.mem_sdiff, Finset.mem_union, not_or]
  tauto

/-- Over no constants, `suppOver ∅ x` is `permSupp x`. -/
@[simp]
theorem suppOver_empty (x : X) :
    suppOver (Atom := Atom) ∅ x = permSupp (Atom := Atom) x := by
  simp [suppOver]

/-- Relative least support is equivariant under `FixingPerm Atom C`. -/
theorem suppOver_smul (C : Finset Atom) (π : FixingPerm Atom C) (x : X) :
    suppOver (Atom := Atom) C (π • x) = (suppOver (Atom := Atom) C x).image π.1 := by
  change permSupp (Atom := Atom) (π.1 • x) \ C = (permSupp (Atom := Atom) x \ C).image π.1
  rw [permSupp_smul]
  ext a
  simp only [Finset.mem_sdiff, Finset.mem_image]
  constructor
  · rintro ⟨⟨b, hb, rfl⟩, haC⟩
    refine ⟨b, ⟨hb, fun hbC => haC ?_⟩, rfl⟩
    exact (fixingPerm_mem_iff π b).mpr hbC
  · rintro ⟨b, ⟨hb, hbC⟩, rfl⟩
    exact ⟨⟨b, hb, rfl⟩, fun h => hbC ((fixingPerm_mem_iff π b).mp h)⟩

/-- Elements in the same `FixingPerm Atom C`-orbit have relative least supports of equal size. -/
theorem suppOver_card_smul (C : Finset Atom) (π : FixingPerm Atom C) (x : X) :
    (suppOver (Atom := Atom) C (π • x)).card = (suppOver (Atom := Atom) C x).card := by
  rw [suppOver_smul, Finset.card_image_of_injective _ π.1.injective]

/-- Two automorphisms in `FixingPerm Atom C` agreeing on `suppOver C x` act identically on `x`. -/
theorem smul_eq_of_agree_on_suppOver {C : Finset Atom} {x : X}
    {π σ : FixingPerm Atom C}
    (h : ∀ a ∈ suppOver (Atom := Atom) C x, π.1 a = σ.1 a) : π • x = σ • x := by
  apply smul_eq_of_agree_on_permSupp (Atom := Atom)
  intro a ha
  by_cases haC : a ∈ C
  · rw [fixingPerm_apply_of_mem π haC, fixingPerm_apply_of_mem σ haC]
  · exact h a (Finset.mem_sdiff.mpr ⟨ha, haC⟩)

/-- An element has empty relative support over `C` iff it is fixed by every automorphism in
`FixingPerm Atom C`. -/
theorem suppOver_eq_empty_iff (C : Finset Atom) (x : X) :
    suppOver (Atom := Atom) C x = ∅ ↔ ∀ π : FixingPerm Atom C, π • x = x := by
  constructor
  · intro h π
    apply suppOver_supports (Atom := Atom) C x π
    intro a ha
    rw [h] at ha
    exact absurd ha (Finset.notMem_empty a)
  · intro h
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    exact Finset.notMem_empty a (suppOver_subset (C := C) (S := ∅) (fun π _ => h π) ha)

end SuppProperties

end PermNominal

/-! ### Orbit counts, bridge to `OrbitFinite`, and Lemma 2 -/

section OrbitBounds

variable {G A X Y : Type*} [Group G]

/-- A set `K` has at most `l` `G`-orbits when it is covered by the `G`-orbits of a finite set of
at most `l` representatives inside `K`. -/
def HasAtMostOrbits (G : Type*) [Group G] {X : Type*} [MulAction G X]
    (K : Set X) (l : ℕ) : Prop :=
  ∃ reps : Finset X, reps.card ≤ l ∧ (↑reps : Set X) ⊆ K ∧
    ∀ x ∈ K, ∃ y ∈ reps, x ∈ MulAction.orbit G y

/-- Monotonicity of orbit bounds in `l`. -/
theorem HasAtMostOrbits.mono [MulAction G X] {K : Set X} {l₁ l₂ : ℕ}
    (h : HasAtMostOrbits G K l₁) (hle : l₁ ≤ l₂) : HasAtMostOrbits G K l₂ := by
  obtain ⟨reps, hcard, hsub, hcov⟩ := h
  exact ⟨reps, hcard.trans hle, hsub, hcov⟩

/-- The empty set has `0` orbits. -/
theorem hasAtMostOrbits_empty [MulAction G X] : HasAtMostOrbits G (∅ : Set X) 0 :=
  ⟨∅, le_rfl, by simp, fun _ hx => False.elim hx⟩

/-- A `G`-equivariant image of a set with at most `l` orbits has at most `l` orbits. -/
theorem HasAtMostOrbits.image [MulAction G X] [MulAction G Y]
    {K : Set X} {l : ℕ} (hK : HasAtMostOrbits G K l) {f : X → Y}
    (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    HasAtMostOrbits G (f '' K) l := by
  classical
  obtain ⟨reps, hcard, hsub, hcov⟩ := hK
  refine ⟨reps.image f, (Finset.card_image_le).trans hcard, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact ⟨x, hsub hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨r, hr, g, rfl⟩ := hcov x hx
    exact ⟨f r, Finset.mem_image_of_mem f hr, g, (hf g r).symm⟩

/-- Any subset of a set with at most `l` `G`-orbits is covered by at most `l` `G`-orbits with
representatives inside the subset. -/
theorem HasAtMostOrbits.subset [MulAction G X] {K₁ K₂ : Set X} {l : ℕ}
    (hK₂ : HasAtMostOrbits G K₂ l) (hsub : K₁ ⊆ K₂) :
    HasAtMostOrbits G K₁ l := by
  classical
  obtain ⟨reps, hcard, -, hcov⟩ := hK₂
  let hit : Finset X := reps.filter fun r => ∃ x ∈ K₁, x ∈ MulAction.orbit G r
  have hpick : ∀ r ∈ hit, ∃ x ∈ K₁, x ∈ MulAction.orbit G r := fun r hr =>
    (Finset.mem_filter.mp hr).2
  choose pick hpick_mem hpick_orb using hpick
  let reps' : Finset X := hit.attach.image fun r => pick r.1 r.2
  refine ⟨reps', ?_, ?_, ?_⟩
  · calc reps'.card ≤ hit.attach.card := Finset.card_image_le
      _ = hit.card := Finset.card_attach
      _ ≤ reps.card := Finset.card_filter_le _ _
      _ ≤ l := hcard
  · intro x hx
    obtain ⟨⟨r, hr⟩, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact hpick_mem r hr
  · intro x hx
    obtain ⟨r, hr, hxr⟩ := hcov x (hsub hx)
    have hrhit : r ∈ hit := Finset.mem_filter.mpr ⟨hr, x, hx, hxr⟩
    refine ⟨pick r hrhit, Finset.mem_image.mpr ⟨⟨r, hrhit⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
    obtain ⟨g₁, rfl⟩ := hxr
    obtain ⟨g₂, hg₂⟩ := hpick_orb r hrhit
    refine ⟨g₁ * g₂⁻¹, ?_⟩
    dsimp only at hg₂ ⊢
    rw [mul_smul, ← hg₂, inv_smul_smul]

/-- For a `G`-invariant set `K₁`, if `f : X → Y` is equivariant and injective on `K₁` with
`f '' K₁ ⊆ K₂`, then `K₁` has at most as many orbits as `K₂`. -/
theorem HasAtMostOrbits.of_injOn [MulAction G X] [MulAction G Y]
    {K₁ : Set X} {K₂ : Set Y} {l : ℕ} (hK₂ : HasAtMostOrbits G K₂ l)
    {f : X → Y} (hf_eqv : ∀ (g : G) (x : X), f (g • x) = g • f x)
    (hf_maps : Set.MapsTo f K₁ K₂) (hf_inj : Set.InjOn f K₁)
    (hinv₁ : ∀ (g : G) {x}, x ∈ K₁ → g • x ∈ K₁) :
    HasAtMostOrbits G K₁ l := by
  classical
  have himg : HasAtMostOrbits G (f '' K₁) l :=
    hK₂.subset (Set.image_subset_iff.mpr hf_maps)
  obtain ⟨reps, hcard, hsub, hcov⟩ := himg
  have hpre : ∀ y ∈ reps, ∃ x ∈ K₁, f x = y := fun y hy => hsub hy
  choose pre hpre_mem hpre_eq using hpre
  refine ⟨reps.attach.image fun y => pre y.1 y.2, ?_, ?_, ?_⟩
  · calc (reps.attach.image fun y => pre y.1 y.2).card ≤ reps.attach.card := Finset.card_image_le
      _ = reps.card := Finset.card_attach
      _ ≤ l := hcard
  · intro x hx
    obtain ⟨⟨y, hy⟩, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact hpre_mem y hy
  · intro x hx
    obtain ⟨y, hy, g, hgy⟩ := hcov (f x) ⟨x, hx, rfl⟩
    dsimp only at hgy
    refine ⟨pre y hy, Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩, g, ?_⟩
    dsimp only
    apply hf_inj (hinv₁ g (hpre_mem y hy)) hx
    rw [hf_eqv, hpre_eq y hy, hgy]

/-- Union of two sets with bounded orbit counts has bounded orbit count. -/
theorem HasAtMostOrbits.union [MulAction G X] {K₁ K₂ : Set X} {l₁ l₂ : ℕ}
    (h₁ : HasAtMostOrbits G K₁ l₁) (h₂ : HasAtMostOrbits G K₂ l₂) :
    HasAtMostOrbits G (K₁ ∪ K₂) (l₁ + l₂) := by
  classical
  obtain ⟨r₁, hc₁, hs₁, hv₁⟩ := h₁
  obtain ⟨r₂, hc₂, hs₂, hv₂⟩ := h₂
  refine ⟨r₁ ∪ r₂, (Finset.card_union_le r₁ r₂).trans (Nat.add_le_add hc₁ hc₂), ?_, ?_⟩
  · rw [Finset.coe_union]
    exact Set.union_subset_union hs₁ hs₂
  · intro x hx
    rcases hx with hx₁ | hx₂
    · obtain ⟨y, hy, ho⟩ := hv₁ x hx₁
      exact ⟨y, Finset.mem_union_left _ hy, ho⟩
    · obtain ⟨y, hy, ho⟩ := hv₂ x hx₂
      exact ⟨y, Finset.mem_union_right _ hy, ho⟩

/-- Disjoint union of two sets with bounded orbit counts has bounded orbit count. -/
theorem HasAtMostOrbits.sum [MulAction G X] [MulAction G Y]
    {K₁ : Set X} {K₂ : Set Y} {l₁ l₂ : ℕ}
    (h₁ : HasAtMostOrbits G K₁ l₁) (h₂ : HasAtMostOrbits G K₂ l₂) :
    HasAtMostOrbits G (Sum.inl '' K₁ ∪ Sum.inr '' K₂) (l₁ + l₂) :=
  (h₁.image fun _ _ => rfl).union (h₂.image fun _ _ => rfl)

/-- Bridge to `Cslib.Nominal.OrbitFinite`: for a `G`-equivariant set `K`, `OrbitFinite G A K`
holds if and only if `K` has finitely many `G`-orbits. -/
theorem orbitFinite_iff_exists_hasAtMostOrbits [MulAction G A] [MulAction G X]
    {K : Set X} (hEqv : ∀ g : G, g • K = K) :
    OrbitFinite G A K ↔ ∃ l, HasAtMostOrbits G K l := by
  constructor
  · rintro ⟨S, _, reps, hfin, hsub, hcov⟩
    refine ⟨hfin.toFinset.card, hfin.toFinset, le_rfl, ?_, ?_⟩
    · intro x hx
      exact hsub (hfin.mem_toFinset.mp (Finset.mem_coe.mp hx))
    · intro x hx
      obtain ⟨y, hy, g, rfl⟩ := hcov x hx
      exact ⟨y, hfin.mem_toFinset.mpr hy, g.1, rfl⟩
  · rintro ⟨l, reps, _, hsub, hcov⟩
    refine ⟨∅, ?_, (reps : Set X), reps.finite_toSet, hsub, ?_⟩
    · intro g _
      exact hEqv g
    · intro x hx
      obtain ⟨y, hy, g, rfl⟩ := hcov x hx
      have hg : g ∈ fixingSubgroup G ((∅ : Finset A) : Set A) := by
        simp
      exact ⟨y, hy, ⟨g, hg⟩, rfl⟩

/-- **Lemma 2** (Klin, Lasota, and Toruńczyk, FoSSaCS 2021): adding a finite set `T` of constants
preserves orbit-finiteness over equality atoms: if a `C`-invariant set `K` has at most `l` orbits
of `C`-dimension at most `d`, then `K` has at most `l * (|T| + 1) ^ d` orbits over `C ∪ T`. -/
theorem hasAtMostOrbits_add_constants {Atom X : Type*} [Infinite Atom] [DecidableEq Atom]
    [MulAction (Equiv.Perm Atom) X] [PermNominalSet Atom X]
    {C : Finset Atom} (T : Finset Atom) {K : Set X} {l d : ℕ}
    (hinv : ∀ (π : FixingPerm Atom C) {x}, x ∈ K → π • x ∈ K)
    (hK : HasAtMostOrbits (FixingPerm Atom C) K l)
    (hdim : ∀ x ∈ K, (suppOver (Atom := Atom) C x).card ≤ d) :
    HasAtMostOrbits (FixingPerm Atom (C ∪ T)) K (l * (T.card + 1) ^ d) := by
  classical
  obtain ⟨reps, hcard, hsub, hcov⟩ := hK
  -- First treat a single orbit `FixingPerm Atom C • x₀` for `x₀ ∈ K`.
  have hsingle : ∀ x₀ ∈ K,
      HasAtMostOrbits (FixingPerm Atom (C ∪ T))
        (MulAction.orbit (FixingPerm Atom C) x₀) ((T.card + 1) ^ d) := by
    intro x₀ hx₀
    let S₀ : Finset Atom := suppOver (Atom := Atom) C x₀
    let d₀ : ℕ := S₀.card
    have hd₀ : d₀ ≤ d := hdim x₀ hx₀
    obtain ⟨enum⟩ := (⟨Fintype.equivOfCardEq (by simp [d₀])⟩ : Nonempty (Fin d₀ ≃ ↥S₀))
    let profile : FixingPerm Atom C → (Fin d₀ → Option ↥T) := fun π i =>
      if h : π.1 (enum i).1 ∈ T then some ⟨π.1 (enum i).1, h⟩ else none
    let profImage : Finset (Fin d₀ → Option ↥T) :=
      Finset.univ.filter fun p => ∃ π : FixingPerm Atom C, profile π = p
    have hchoose : ∀ p ∈ profImage, ∃ π : FixingPerm Atom C, profile π = p := fun p hp =>
      (Finset.mem_filter.mp hp).2
    choose witness hwitness using hchoose
    let oreps : Finset X := profImage.attach.image fun p => witness p.1 p.2 • x₀
    refine ⟨oreps, ?_, ?_, ?_⟩
    · calc oreps.card ≤ profImage.attach.card := Finset.card_image_le
        _ = profImage.card := Finset.card_attach
        _ ≤ Fintype.card (Fin d₀ → Option ↥T) := Finset.card_le_univ _
        _ = (T.card + 1) ^ d₀ := by simp [Fintype.card_option]
        _ ≤ (T.card + 1) ^ d := Nat.pow_le_pow_right (Nat.succ_pos _) hd₀
    · intro x hx
      obtain ⟨⟨p, hp⟩, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact MulAction.mem_orbit _ _
    · rintro _ ⟨π, rfl⟩
      have hp : profile π ∈ profImage := Finset.mem_filter.mpr ⟨Finset.mem_univ _, π, rfl⟩
      let σ : FixingPerm Atom C := witness (profile π) hp
      have hprof : profile σ = profile π := hwitness (profile π) hp
      refine ⟨σ • x₀, Finset.mem_image.mpr ⟨⟨profile π, hp⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
      -- Map `(σ.1 '' S₀) \ T` to `(π.1 '' S₀) \ T` while fixing `C ∪ T`.
      let A : Finset Atom := (S₀.image σ.1) \ T
      have hA_disj : Disjoint A (C ∪ T) := by
        refine Finset.disjoint_left.mpr fun a ha hCT => ?_
        have ⟨himg, haT⟩ := Finset.mem_sdiff.mp ha
        rcases Finset.mem_union.mp hCT with haC | haT'
        · obtain ⟨b, hbS₀, rfl⟩ := Finset.mem_image.mp himg
          have hbC : b ∈ C := (fixingPerm_mem_iff σ b).mp haC
          exact Finset.disjoint_left.mp (suppOver_disjoint C x₀) hbS₀ hbC
        · exact haT haT'
      let f : Atom → Atom := fun a => π.1 (σ.1⁻¹ a)
      have hf_inj : Set.InjOn f (A : Set Atom) := fun _ _ _ _ h =>
        σ.1.symm.injective (π.1.injective h)
      have hf_notCT : ∀ a ∈ A, f a ∉ C ∪ T := by
        intro a ha hCT
        have ⟨himg, haT⟩ := Finset.mem_sdiff.mp ha
        obtain ⟨b, hbS₀, rfl⟩ := Finset.mem_image.mp himg
        have hfb : f (σ.1 b) = π.1 b := by simp [f]
        rw [hfb] at hCT
        rcases Finset.mem_union.mp hCT with hC | hT
        · have hbC : b ∈ C := (fixingPerm_mem_iff π b).mp hC
          exact Finset.disjoint_left.mp (suppOver_disjoint C x₀) hbS₀ hbC
        · let i : Fin d₀ := enum.symm ⟨b, hbS₀⟩
          have hi : (enum i).1 = b := congrArg Subtype.val (enum.apply_symm_apply ⟨b, hbS₀⟩)
          have hpi := congrFun hprof i
          simp only [profile, hi, hT, haT, ↓reduceDIte] at hpi
          cases hpi
      obtain ⟨θ, hθCT, hθA⟩ := exists_finPerm_fixing_of_injOn hA_disj hf_inj hf_notCT
      have hθmem : θ.1 ∈ fixingSubgroup (Equiv.Perm Atom) ((C ∪ T : Finset Atom) : Set Atom) :=
        mem_fixingPerm_iff.mpr hθCT
      refine ⟨⟨θ.1, hθmem⟩, ?_⟩
      change θ.1 • (σ.1 • x₀) = π.1 • x₀
      rw [← mul_smul]
      apply smul_eq_of_agree_on_permSupp (Atom := Atom)
      intro b hb
      by_cases hbC : b ∈ C
      · change θ.1 (σ.1 b) = π.1 b
        rw [fixingPerm_apply_of_mem σ hbC, fixingPerm_apply_of_mem π hbC]
        exact hθCT b (Finset.mem_union_left _ hbC)
      · have hbS₀ : b ∈ S₀ := Finset.mem_sdiff.mpr ⟨hb, hbC⟩
        let i : Fin d₀ := enum.symm ⟨b, hbS₀⟩
        have hi : (enum i).1 = b := congrArg Subtype.val (enum.apply_symm_apply ⟨b, hbS₀⟩)
        change θ.1 (σ.1 b) = π.1 b
        by_cases hσbT : σ.1 b ∈ T
        · have hpi := congrFun hprof i
          simp only [profile, hi, hσbT, ↓reduceDIte] at hpi
          by_cases hπbT : π.1 b ∈ T
          · simp only [hπbT, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at hpi
            change θ • (σ.1 b) = π.1 b
            rw [hθCT (σ.1 b) (Finset.mem_union_right _ hσbT), hpi]
          · simp only [hπbT, ↓reduceDIte] at hpi
            cases hpi
        · have hmemA : σ.1 b ∈ A :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem σ.1 hbS₀, hσbT⟩
          have hact := hθA (σ.1 b) hmemA
          change θ.1 (σ.1 b) = π.1 (σ.1⁻¹ (σ.1 b)) at hact
          simpa using hact
  -- Combine the representatives across all `≤ l` orbits of `K`.
  have hsingle' : ∀ r ∈ reps,
      ∃ oreps : Finset X, oreps.card ≤ (T.card + 1) ^ d ∧
        (↑oreps : Set X) ⊆ MulAction.orbit (FixingPerm Atom C) r ∧
        ∀ x ∈ MulAction.orbit (FixingPerm Atom C) r,
          ∃ y ∈ oreps, x ∈ MulAction.orbit (FixingPerm Atom (C ∪ T)) y :=
    fun r hr => hsingle r (hsub hr)
  choose oreps horeps_card horeps_sub horeps_cov using hsingle'
  refine ⟨reps.attach.biUnion fun r => oreps r.1 r.2, ?_, ?_, ?_⟩
  · calc (reps.attach.biUnion fun r => oreps r.1 r.2).card
        ≤ ∑ r ∈ reps.attach, (oreps r.1 r.2).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ reps.attach, (T.card + 1) ^ d := Finset.sum_le_sum fun r _ => horeps_card r.1 r.2
      _ = reps.card * (T.card + 1) ^ d := by simp
      _ ≤ l * (T.card + 1) ^ d := Nat.mul_le_mul_right _ hcard
  · intro x hx
    obtain ⟨⟨r, hr⟩, -, hxr⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hx)
    obtain ⟨π, rfl⟩ := horeps_sub r hr hxr
    exact hinv π (hsub hr)
  · intro x hx
    obtain ⟨r, hr, hxr⟩ := hcov x hx
    obtain ⟨y, hy, hxy⟩ := horeps_cov r hr x hxr
    exact ⟨y, Finset.mem_biUnion.mpr ⟨⟨r, hr⟩, Finset.mem_attach _ _, hy⟩, hxy⟩

/-- Equality atoms are oligomorphic on partial register tuples `Fin r → Option Atom`: there are at
most `(r + 1) ^ r` orbits under `Equiv.Perm Atom`. -/
theorem hasAtMostOrbits_fin_option (Atom : Type*) [Infinite Atom] (r : ℕ) :
    HasAtMostOrbits (Equiv.Perm Atom) (Set.univ : Set (Fin r → Option Atom)) ((r + 1) ^ r) := by
  classical
  let pat : (Fin r → Option Atom) → (Fin r → Option (Fin r)) := fun f i =>
    if (f i).isSome then
      some ((Finset.univ.filter fun j : Fin r => f j = f i).min'
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩)
    else none
  have hpat_eq_iff : ∀ (h : Fin r → Option Atom) (i j : Fin r),
      pat h i = pat h j ↔ h i = h j := by
    intro h i j
    by_cases hi : (h i).isSome <;> by_cases hj : (h j).isSome
    · simp only [pat, hi, hj, ↓reduceIte, Option.some.injEq]
      constructor
      · intro hmin
        have hmem1 := Finset.min'_mem (Finset.univ.filter fun k : Fin r => h k = h i)
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
        have hmem2 := Finset.min'_mem (Finset.univ.filter fun k : Fin r => h k = h j)
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
        rw [hmin] at hmem1
        exact (Finset.mem_filter.mp hmem1).2.symm.trans (Finset.mem_filter.mp hmem2).2
      · intro hij
        congr 1
        ext k
        simp [hij]
    · simp only [pat, hi, hj, ↓reduceIte, reduceCtorEq, false_iff]
      intro hij
      rw [hij] at hi
      exact hj hi
    · simp only [pat, hi, hj, ↓reduceIte, reduceCtorEq, false_iff]
      intro hij
      rw [hij] at hi
      exact hi hj
    · have hi' : h i = none := Option.not_isSome_iff_eq_none.mp hi
      have hj' : h j = none := Option.not_isSome_iff_eq_none.mp hj
      simp only [pat, hi, hj, Bool.false_eq_true, ↓reduceIte, true_iff]
      exact hi'.trans hj'.symm
  let imgs : Finset (Fin r → Option (Fin r)) :=
    Finset.univ.filter fun p => ∃ f : Fin r → Option Atom, pat f = p
  have hchoose : ∀ p ∈ imgs, ∃ f : Fin r → Option Atom, pat f = p := fun p hp =>
    (Finset.mem_filter.mp hp).2
  choose rep hrep using hchoose
  refine ⟨imgs.attach.image fun p => rep p.1 p.2, ?_, Set.subset_univ _, ?_⟩
  · calc (imgs.attach.image fun p => rep p.1 p.2).card ≤ imgs.attach.card := Finset.card_image_le
      _ = imgs.card := Finset.card_attach
      _ ≤ Fintype.card (Fin r → Option (Fin r)) := Finset.card_le_univ _
      _ = (r + 1) ^ r := by simp [Fintype.card_option]
  · intro f _
    have hp : pat f ∈ imgs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, rfl⟩
    let g := rep (pat f) hp
    have hpat : pat g = pat f := hrep (pat f) hp
    refine ⟨g, Finset.mem_image.mpr ⟨⟨pat f, hp⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
    have hnone : ∀ i, g i = none ↔ f i = none := by
      intro i
      have hi : pat g i = pat f i := congrFun hpat i
      have h1 : pat g i = none ↔ g i = none := by
        by_cases h : (g i).isSome
        · simp [pat, h, Option.isSome_iff_ne_none.mp h]
        · simp [pat, Option.not_isSome_iff_eq_none.mp h]
      have h2 : pat f i = none ↔ f i = none := by
        by_cases h : (f i).isSome
        · simp [pat, h, Option.isSome_iff_ne_none.mp h]
        · simp [pat, Option.not_isSome_iff_eq_none.mp h]
      rw [← h1, ← h2, hi]
    have heq_iff : ∀ i j, g i = g j ↔ f i = f j := fun i j => by
      rw [← hpat_eq_iff g i j, ← hpat_eq_iff f i j, hpat]
    let A : Finset Atom := Finset.univ.biUnion fun i => (g i).toFinset
    let mapAtom : Atom → Atom := fun a =>
      if h : ∃ i, g i = some a then
        (f (Classical.choose h)).getD a
      else a
    have hmap_spec : ∀ i a, g i = some a → f i = some (mapAtom a) := by
      intro i a hgi
      have hex : ∃ j, g j = some a := ⟨i, hgi⟩
      set j := Classical.choose hex
      have hgj : g j = some a := Classical.choose_spec hex
      have hfj_eq : f j = f i := (heq_iff j i).mp (hgj.trans hgi.symm)
      have hfi_ne : f i ≠ none := fun h => by
        have h' := (hnone i).mpr h
        rw [h'] at hgi
        cases hgi
      obtain ⟨b, hfb⟩ := Option.ne_none_iff_exists'.mp hfi_ne
      simp only [mapAtom, hex, ↓reduceDIte, j, hfj_eq, hfb, Option.getD_some]
    have hmap_inj : Set.InjOn mapAtom (A : Set Atom) := by
      intro a₁ ha₁ a₂ ha₂ hEq
      obtain ⟨i₁, -, hgi₁⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp ha₁)
      obtain ⟨i₂, -, hgi₂⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp ha₂)
      simp only [Option.mem_toFinset] at hgi₁ hgi₂
      have hf₁ := hmap_spec i₁ a₁ hgi₁
      have hf₂ := hmap_spec i₂ a₂ hgi₂
      have hfeq : f i₁ = f i₂ := by rw [hf₁, hf₂, hEq]
      have hgeq : g i₁ = g i₂ := (heq_iff i₁ i₂).mpr hfeq
      rw [hgi₁, hgi₂] at hgeq
      exact Option.some.inj hgeq
    obtain ⟨π, -, hπ⟩ := exists_finPerm_fixing_of_injOn (C := ∅) (A := A)
      (Finset.disjoint_empty_right A) hmap_inj (fun _ _ => Finset.notMem_empty _)
    refine ⟨π.1, funext fun i => ?_⟩
    dsimp only
    rw [Pi.smul_apply]
    cases hgi : g i with
    | none =>
      rw [Option.smul_none, (hnone i).mp hgi]
    | some a =>
      have haA : a ∈ A := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hgi]⟩
      rw [Option.smul_some, hmap_spec i a hgi]
      exact congrArg some (hπ a haA)

/-- `Set.univ : Set (Fin r → Option Atom)` is orbit-finite under `Equiv.Perm Atom`. -/
theorem orbitFinite_fin_option (Atom : Type*) [Infinite Atom] (r : ℕ) :
    OrbitFinite (Equiv.Perm Atom) Atom (Set.univ : Set (Fin r → Option Atom)) :=
  (orbitFinite_iff_exists_hasAtMostOrbits (fun _ => Set.smul_set_univ)).mpr
    ⟨(r + 1) ^ r, hasAtMostOrbits_fin_option Atom r⟩

end OrbitBounds

end Cslib.Nominal
