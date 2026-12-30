/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.Characters
public import Mathlib.GroupTheory.IsPerfect

/-!
# Key sections, with internal products recorded one factor at a time
-/

@[expose] public section

namespace HeinekenWitness.Key

open Subgroup hiding commutator

/-- The center of a subgroup considered as a subgroup of its ambient group. -/
def innerCenter {G : Type*} [Group G] (R : Subgroup G) := R ⊓ centralizer (R : Set G)

/-- An injective homomorphism carries the embedded center of a subgroup onto the embedded center
of its image. -/
theorem map_inside {G L : Type*} [Group G] [Group L] (f : G →* L) (hf : Function.Injective f)
    (H : Subgroup G) :
    (innerCenter H).map f = innerCenter (H.map f) := by
  ext x
  constructor
  · rintro ⟨a, ⟨ha, hz⟩, rfl⟩
    refine ⟨⟨a, ha, rfl⟩, mem_centralizer_iff.mpr ?_⟩
    rintro _ ⟨y, hy, rfl⟩; simpa only [map_mul] using congrArg f (mem_centralizer_iff.mp hz y hy)
  · rintro ⟨⟨a, ha, rfl⟩, hz⟩
    refine ⟨a, ⟨ha, mem_centralizer_iff.mpr (fun y hy => hf ?_)⟩, rfl⟩
    simpa only [map_mul] using mem_centralizer_iff.mp hz (f y) ⟨y, hy, rfl⟩

/-- The derived subgroup of the ambient group. -/
abbrev R (G : Type*) [Group G] := _root_.commutator G
/-- The center of the derived subgroup, considered inside the ambient group. -/
abbrev J (G : Type*) [Group G] := innerCenter (R G)
/-- The intersection of a block's derived subgroup with the center of the ambient derived
subgroup. -/
abbrev lineOf {G : Type*} [Group G] (D : Subgroup G) := ⁅D, D⁆ ⊓ J G

/-- `Factors Y C` records the portion `Y / J` of the product and the corresponding summand `C`
of the center. A new factor is independent of all preceding factors, not merely pairwise disjoint.
-/
inductive Factors (G : Type*) [Group G] : Subgroup G → Subgroup G → Prop where
  /-- Start with the derived center and the center of the whole group. -/
  | start : Factors G (J G) (center G)
  /-- Adjoin a normal full preimage independent modulo the derived center, with its central line
  independent of the previous lines and the center of the whole group. -/
  | append {Y C D W U : Subgroup G} : Factors G Y C → D.Normal → J G ≤ D → D ≤ R G →
      Nonempty (W ≃* P) → U ≤ J G → D = W ⊔ U → Disjoint W U →
      D ⊓ Y = J G → ⁅D, Y⁆ ≤ J G → Disjoint (lineOf D) C →
      Factors G (D ⊔ Y) (lineOf D ⊔ C)

/-- No nontrivial quotient of the indicated prime-power order. -/
def PerfectAt (p : ℕ) (G : Type*) [Group G] :=
  ∀ (K : Subgroup G) [K.Normal], IsPGroup p (G ⧸ K) → K = ⊤

/-- The finite key groups for the chosen group of order `11^5`. -/
structure Member (G : Type*) [Group G] : Prop where
  /-- The key group is finite. -/
  finite : Finite G
  /-- The key group has no nontrivial eleven-group quotient. -/
  perfect : PerfectAt 11 G
  /-- Every normal five-subgroup is trivial. -/
  noFive : ∀ K : Subgroup G, K.Normal → IsPGroup 5 K → K = ⊥
  /-- The derived subgroup is an eleven-group. -/
  derived : IsPGroup 11 (R G)
  /-- All fifth powers belong to the derived subgroup. -/
  fifth : ∀ g : G, g ^ 5 ∈ R G
  /-- The lifted factors and their independent central lines exhaust the derived group and its
  center. -/
  factors : Factors G (R G) (J G)

private instance instElevenPrime : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- The condition that fifth powers belong to the derived subgroup descends through surjections.
-/
theorem fifth_image {G L : Type*} [Group G] [Group L] (f : G →* L) (hf : Function.Surjective f)
    (h : ∀ x : G, x ^ 5 ∈ R G) (y : L) : y ^ 5 ∈ R L := by
  obtain ⟨x, rfl⟩ := hf y
  rw [← map_pow]
  change f (x ^ 5) ∈ _root_.commutator L
  rw [← map_commutator_of_surjective hf]
  exact ⟨x ^ 5, h x, rfl⟩

/-- A finite group whose abelianization has exponent dividing five has no nontrivial eleven-group
quotient. -/
theorem perfect_of_fifth {G : Type*} [Group G] [Finite G] (h : ∀ x : G, x ^ 5 ∈ R G) :
    PerfectAt 11 G := by
  intro K hK hp
  let B := G ⧸ K
  let E := B ⧸ R B
  have h₅ := fifth_image (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K) h
  have he : R B = ⊤ := by
    apply top_unique
    intro x _
    let v : E := QuotientGroup.mk' (R B) x
    have hv : v ^ 5 = 1 := by
      change QuotientGroup.mk' (R B) x ^ 5 = 1
      rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr (h₅ x)
    obtain ⟨n, hn⟩ := hp.to_quotient (R B) v
    have ho := Nat.eq_one_of_dvd_coprimes ((by decide : Nat.Coprime 5 11).pow_right n)
      (orderOf_dvd_of_pow_eq_one hv) (orderOf_dvd_of_pow_eq_one hn)
    exact (QuotientGroup.eq_one_iff x).mp (orderOf_eq_one_iff.mp ho)
  let instNilB : Group.IsNilpotent B := hp.isNilpotent
  apply top_unique
  intro x _
  apply (QuotientGroup.eq_one_iff x).mp
  by_contra hn
  let instNtB : Nontrivial B := ⟨⟨_, _, hn⟩⟩
  exact (Group.IsSolvable.commutator_lt_top_of_nontrivial B).ne he

end HeinekenWitness.Key
