/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Finite groups in a join of two varieties (Kourovka Notebook Problem 8.22)

Kourovka Notebook, Archive of Solved Problems, Problem 8.22 (L. G. Kovács): if `G` is a
(non-abelian) finite group contained in a join `𝔄 ∨ 𝔅` of two varieties `𝔄`, `𝔅` of groups, must
there exist finite groups `A ∈ 𝔄`, `B ∈ 𝔅` such that `G` is a section of the direct product `A × B`?
-/

module

import Mathlib.NumberTheory.PrimesCongruentOne
import MathlibExt.GroupTheory.VarietyJoinFiniteSectionKourovka8Problem22.Evaluation
public import MathlibExt.GroupTheory.FormationVarietyPGroupsKourovka11Problem21
public import MathlibExt.GroupTheory.NilpotentClassFourVarietyLatticeKourovka3Problem53Defs

@[expose] public section

namespace MathlibExt.GroupTheory.VarietyJoinFiniteSectionKourovka8Problem22Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 8.22 (L. G.
Kovács). UnsolvedMath record UM-00700474 (`KOU-8.22`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

A variety is given by its set of laws, a fully invariant subgroup of `FreeGroup ℕ`
(`IsFullyInvariant` of Kourovka 3.53); membership is `SatisfiesLaws`
from `MathlibExt/GroupTheory/FormationVarietyPGroupsKourovka11Problem21.lean`. The laws of the
join are the laws common to both varieties, `VA ⊓ VB`. A section of `X` is a quotient of a subgroup
of `X`. The parenthetical non-abelian is kept as a hypothesis on `G`.

The proof here uses a different obstruction from abelianness. The two varieties force a
particular word `W` to be a law in all their finite members. Two readings of words agree
on every substitution of `W`. The first reading vanishes on the laws of the first variety,
and the readings agree on the laws of the second. The kernel of the second reading has
finite index, and the quotient by its normal core separates `W` from the common laws.
-/

open MathlibExt.GroupTheory.NilpotentClassFourVarietyLatticeKourovka3Problem53Wanted
  (IsFullyInvariant)
open MathlibExt.GroupTheory.FormationVarietyPGroupsKourovka11Problem21Wanted

/-- `G` is a section of `X`: `G` is isomorphic to a quotient `K / L` of a subgroup `K` of `X`. -/
def IsSection (G X : Type*) [Group G] [Group X] : Prop :=
  ∃ (K : Subgroup X) (L : Subgroup K) (_ : L.Normal), Nonempty (K ⧸ L ≃* G)

/-- Kourovka 8.22 (L. G. Kovács): for varieties `𝔄` and `𝔅` with sets of laws `VA` and `VB` (fully
invariant subgroups of `FreeGroup ℕ`), every finite non-abelian group in the join `𝔄 ∨ 𝔅`, whose
laws are `VA ⊓ VB`, is a section of `A × B` for some finite `A ∈ 𝔄` and finite `B ∈ 𝔅`. -/
def finiteGroupInJoinIsSectionOfProduct : Prop :=
  ∀ VA VB : Subgroup (FreeGroup ℕ), IsFullyInvariant VA → IsFullyInvariant VB →
    ∀ (G : Type) [Group G] [Finite G], (∃ x y : G, x * y ≠ y * x) →
      SatisfiesLaws (VA ⊓ VB : Subgroup (FreeGroup ℕ)) G →
      ∃ (A B : Type) (_ : Group A) (_ : Group B), Finite A ∧ Finite B ∧
        SatisfiesLaws VA A ∧ SatisfiesLaws VB B ∧ IsSection G (A × B)

open GroupLawSeparation
open scoped commutatorElement

private abbrev Word := FreeGroup ℕ

-- Impose a subgroup condition under every substitution of words for letters.
private def laws (N : Subgroup Word) : Subgroup Word where
  carrier := {w | ∀ θ : Word →* Word, θ w ∈ N}
  one_mem' θ := by rw [map_one]; exact N.one_mem
  mul_mem' hu hv θ := by rw [map_mul]; exact N.mul_mem (hu θ) (hv θ)
  inv_mem' hu θ := by rw [map_inv]; exact N.inv_mem (hu θ)

private theorem laws_invariant (N : Subgroup Word) : IsFullyInvariant (laws N) := by
  rintro θ _ ⟨w, hw, rfl⟩ ψ
  exact hw (ψ.comp θ)

private theorem lift_assignment {X Y : Type} [Group X] [Group Y]
    (p : X →* Y) (hp : Function.Surjective p) (ψ : Word →* Y) :
    ∃ θ : Word →* X, p.comp θ = ψ := by
  choose x hx using fun i => hp (ψ (FreeGroup.of i))
  exact ⟨FreeGroup.lift x, FreeGroup.ext_hom _ _ fun i => by simpa using hx i⟩

private theorem quotient_law (N : Subgroup Word) {w : Word} (hw : w ∈ laws N)
    (ψ : Word →* Word ⧸ N.normalCore) : ψ w = 1 := by
  obtain ⟨θ, rfl⟩ := lift_assignment _ (QuotientGroup.mk'_surjective N.normalCore) ψ
  exact (QuotientGroup.eq_one_iff _).mpr fun z => hw ((MulAut.conj z).toMonoidHom.comp θ)

private theorem section_law {A B G : Type} [Group A] [Group B] [Group G]
    (hA : ∀ ψ : Word →* A, ψ W = 1) (hB : ∀ ψ : Word →* B, ψ W = 1)
    (hs : IsSection G (A × B)) (ψ : Word →* G) : ψ W = 1 := by
  obtain ⟨K, L, _, ⟨e⟩⟩ := hs
  let p := e.toMonoidHom.comp (QuotientGroup.mk' L)
  obtain ⟨θ, rfl⟩ := lift_assignment p (e.surjective.comp (QuotientGroup.mk'_surjective L)) ψ
  have h : θ W = 1 := Subtype.ext (Prod.ext
    (hA ((MonoidHom.fst ..).comp (K.subtype.comp θ)))
    (hB ((MonoidHom.snd ..).comp (K.subtype.comp θ))))
  rw [MonoidHom.comp_apply, h, map_one]

-- An odd prime index can be made indistinguishable from one in any finite group.
private theorem finite_law {A : Type} [Group A] [Finite A]
    (h : ∀ p : ℕ, p.Prime → Odd p → ∀ ψ : Word →* A, ψ (E p) = ψ W)
    (ψ : Word →* A) : ψ W = 1 := by
  obtain ⟨p, hp, hgt, hm⟩ := Nat.exists_prime_gt_modEq_one 2 (Nat.card_pos (α := A)).ne'
  have e : ψ (.of 6) ^ p = ψ (.of 6) ^ 1 := pow_eq_pow_of_modEq hm pow_card_eq_one'
  rw [← h p hp (hp.odd_of_ne_two hgt.ne') ψ]
  simp only [E, map_mul, map_inv, map_commutatorElement, map_pow, e, mul_inv_cancel]

private theorem noncomm {G : Type} [Group G] (ψ : Word →* G) (h : ψ W ≠ 1) :
    ∃ x y : G, x * y ≠ y * x := by
  by_contra! he
  have hc (x y : G) : ⁅x, y⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr (he x y)
  exact h (by simp only [W, E, map_mul, map_inv, map_commutatorElement, hc, inv_one, mul_one])

private theorem reads_mul {M : Type} [AddCommGroup M] [Module F M]
    {B : M →ₗ[F] M →ₗ[F] F} {I : Subgroup Word} {f : I →* Lift B}
    {x y : Word} {c d : F} (hx : Reads f x c) (hy : Reads f y d) : Reads f (x * y) (c + d) := by
  obtain ⟨a, rfl, ha⟩ := hx
  obtain ⟨b, rfl, hb⟩ := hy
  exact ⟨a * b, rfl, by rw [map_mul, ha, hb, Lift.center_add]⟩

private theorem reads_inv {M : Type} [AddCommGroup M] [Module F M]
    {B : M →ₗ[F] M →ₗ[F] F} {I : Subgroup Word} {f : I →* Lift B}
    {x : Word} {c : F} (hx : Reads f x c) : Reads f x⁻¹ c := by
  obtain ⟨a, rfl, ha⟩ := hx
  refine ⟨a⁻¹, rfl, ?_⟩
  rw [map_inv, ha]
  apply inv_eq_of_mul_eq_one_right
  rw [← Lift.center_add, add_twice]
  rfl

private theorem read_zero_iff {M : Type} [AddCommGroup M] [Module F M]
    {B : M →ₗ[F] M →ₗ[F] F} {I : Subgroup Word} {f : I →* Lift B}
    {x : Word} {c : F} (hx : Reads f x c) : x ∈ f.ker.map I.subtype ↔ c = 0 := by
  obtain ⟨a, rfl, ha⟩ := hx
  change I.subtype a ∈ f.ker.map I.subtype ↔ _
  rw [Subgroup.mem_map_iff_mem I.subtype_injective, MonoidHom.mem_ker, ha]
  exact ⟨fun h => congrArg Lift.z h, fun h => by rw [h]; rfl⟩

private def agreement {l : K →ₗ[F] F} {I J : Subgroup Word}
    (f : I →* Lift (slopeForm l)) (g : J →* Lift pairForm) : Subgroup Word where
  carrier := {w | ∃ c, Reads f w c ∧ Reads g w c}
  one_mem' := ⟨0, ⟨1, rfl, map_one f⟩, ⟨1, rfl, map_one g⟩⟩
  mul_mem' := by
    rintro _ _ ⟨c, hx, hy⟩ ⟨d, hu, hv⟩
    exact ⟨c + d, reads_mul hx hu, reads_mul hy hv⟩
  inv_mem' := by
    rintro _ ⟨c, hx, hy⟩
    exact ⟨c, reads_inv hx, reads_inv hy⟩

/--
The statement of 8.22 is false. The Kourovka Archive cites Storozhev (1995), who
constructs two pseudoabelian varieties `𝔐₁`, `𝔐₂` (each non-abelian, defined by one word in two
variables, with only abelian finite groups) whose join contains a finite non-abelian group `G`;
every finite `A ∈ 𝔐₁`, `B ∈ 𝔐₂` is abelian, so `G` is not a section of `A × B`. Source: E. I.
Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st
issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 8.22 (L. G. Kovács);
resolution: A. Storozhev, On the join of varieties of groups, Bull. Austral. Math. Soc. 51 (1995),
287-290, Kourovka Archive, Problem 8.22; paper, abstract: two pseudoabelian group
varieties, each defined by one word in two variables, whose join is not pseudoabelian,
https://doi.org/10.1017/S0004972700014118.
-/
public theorem finiteGroupInJoinIsSectionOfProduct_refuted :
    ¬ finiteGroupInJoinIsSectionOfProduct := by
  intro hall
  obtain ⟨l, I, J, f, g, c, hJ, hc, he⟩ := exists_readings
  let VA := laws (f.ker.map I.subtype)
  let VB := laws (agreement f g)
  have h₃ (θ : Word →* Word) : Reads f (θ W) (c θ) :=
    (he θ).2 3 Nat.prime_three ⟨1, rfl⟩
  -- In the first variety every odd prime word agrees with W. The second kills W.
  have hA (p : ℕ) (hp : p.Prime) (ho : Odd p) : E p * W⁻¹ ∈ VA := by
    intro θ
    rw [map_mul, map_inv]
    exact (read_zero_iff (reads_mul ((he θ).2 p hp ho) (reads_inv (h₃ θ)))).mpr (add_twice _)
  have hB : W ∈ VB := fun θ => ⟨c θ, h₃ θ, (he θ).1⟩
  -- The second homomorphism detects W but kills the common laws on every substitution.
  let N := g.ker.map J.subtype
  have hN : N.FiniteIndex := by
    rw [Subgroup.finiteIndex_iff, Subgroup.index_map_subtype]
    exact mul_ne_zero Subgroup.index_ne_zero hJ.index_ne_zero
  have hW : QuotientGroup.mk' N.normalCore W ≠ 1 := by
    intro hw
    exact one_ne_zero (hc.symm.trans ((read_zero_iff (he (MonoidHom.id _)).1).mp
      (N.normalCore_le ((QuotientGroup.eq_one_iff _).mp hw))))
  have hG : SatisfiesLaws (VA ⊓ VB : Subgroup Word) (Word ⧸ N.normalCore) := by
    intro w hw ψ
    apply quotient_law N _ ψ
    intro θ
    obtain ⟨d, hx, hy⟩ := hw.2 θ
    exact (read_zero_iff hy).mpr ((read_zero_iff hx).mp (hw.1 θ))
  obtain ⟨A, B, _, _, _, _, ha, hb, hs⟩ := hall VA VB (laws_invariant _) (laws_invariant _)
    _ (noncomm _ hW) hG
  apply hW
  refine section_law (finite_law ?_) (hb W hB) hs _
  intro p hp ho ψ
  simpa only [map_mul, map_inv, mul_inv_eq_one] using ha _ (hA p hp ho) ψ

end MathlibExt.GroupTheory.VarietyJoinFiniteSectionKourovka8Problem22Wanted
