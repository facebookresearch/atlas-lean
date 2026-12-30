/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Field.ZMod
public import MathlibExt.GroupTheory.ZassenhausConjecture.ExampleGroup
public import MathlibExt.GroupTheory.ZassenhausConjecture.PlaneBlocks

/-!
# The normal-plane blocks in the concrete group ring

First form the two commuting families in the algebra of the normal subgroup. Their products
remain complete and orthogonal on inclusion into the noncommutative group algebra.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.ZassenhausConjecture

open MonoidAlgebra

/-- **First prime.** The first coefficient field has prime characteristic $7$.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§1, Theorem A)][eisele-margolis2018zassenhaus]. -/
scoped instance primeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- **Second prime.** The second coefficient field has prime characteristic $19$.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§1, Theorem A)][eisele-margolis2018zassenhaus]. -/
scoped instance primeNineteen : Fact (Nat.Prime 19) := ⟨by decide⟩

private theorem complete_products {I J R : Type*} [Fintype I] [Fintype J] [CommRing R]
    {e : I → R} {f : J → R} (he : CompleteOrthogonalIdempotents e)
    (hf : CompleteOrthogonalIdempotents f) :
    CompleteOrthogonalIdempotents (fun a : I × J ↦ e a.1 * f a.2) := by
  classical
  apply CompleteOrthogonalIdempotents.iff_ortho_complete.mpr
  constructor
  · rintro ⟨i, j⟩ ⟨k, l⟩ h
    change e i * f j * (e k * f l) = 0
    rw [mul_mul_mul_comm]
    by_cases hik : i = k
    · have hjl : j ≠ l := fun hjl ↦ h (Prod.ext hik hjl)
      rw [hf.ortho hjl, mul_zero]
    · rw [he.ortho hik, zero_mul]
  · simp only [Fintype.sum_prod_type, ← Finset.mul_sum, hf.complete, mul_one, he.complete]

/-- **First plane embedding.** The additive map $(x,y)\mapsto(x+yX,0)$ includes the plane
over $\mathbb F_7$ into the normal subgroup.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§1, Theorem A)][eisele-margolis2018zassenhaus]. -/
def firstPlane : Multiplicative (ZMod 7 × ZMod 7) →* Multiplicative CoordinateRing :=
  AddMonoidHom.toMultiplicative
    { toFun := fun z ↦ (⟨z.1, z.2⟩, 0)
      map_zero' := rfl
      map_add' := fun _ _ ↦ Prod.ext rfl (zero_add _).symm }

/-- **Second plane embedding.** The additive map $(x,y)\mapsto(0,x+yY)$ includes the plane
over $\mathbb F_{19}$ into the normal subgroup.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§1, Theorem A)][eisele-margolis2018zassenhaus]. -/
def secondPlane : Multiplicative (ZMod 19 × ZMod 19) →* Multiplicative CoordinateRing :=
  AddMonoidHom.toMultiplicative
    { toFun := fun z ↦ (0, ⟨z.1, z.2⟩)
      map_zero' := rfl
      map_add' := fun _ _ ↦ Prod.ext (zero_add _).symm rfl }

/-- **Plane block indices.** A block pairs one of the nine rational plane indices over
$\mathbb F_7$ with one of the twenty-one over $\mathbb F_{19}$. Each plane has one trivial index
and one for each line through its origin.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§5, Definitions 5.3–5.4; §7, Lemma 7.10)][eisele-margolis2018zassenhaus]. -/
abbrev PlaneBlockIndex := Option (Option (ZMod 7)) × Option (Option (ZMod 19))

/-- **Normal-subgroup block.** For an index $(i,j)$ multiply the images of the two rational
plane idempotents in the algebra of the normal subgroup.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§5, character idempotents; product realization here)][eisele-margolis2018zassenhaus]. -/
noncomputable def normalBlock (a : PlaneBlockIndex) :
    MonoidAlgebra ℚ (Multiplicative CoordinateRing) :=
  mapDomainRingHom ℚ firstPlane (planeBlock (ZMod 7) a.1) *
    mapDomainRingHom ℚ secondPlane (planeBlock (ZMod 19) a.2)

/-- **Rational group-ring block.** The block $E_{ij}$ is the image of the product of the
corresponding plane idempotents under the inclusion of the normal subgroup in $G$.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§5, character idempotents; product realization here)][eisele-margolis2018zassenhaus]. -/
noncomputable def groupBlock (a : PlaneBlockIndex) : MonoidAlgebra ℚ ExampleGroup :=
  mapDomainRingHom ℚ SemidirectProduct.inl (normalBlock a)

/-- **Blocks of the abelian normal subgroup.** The products of the two plane block families
form a complete set of orthogonal idempotents in $\mathbb Q[N]$.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§5, character idempotents; product realization here)][eisele-margolis2018zassenhaus]. -/
theorem complete_normalBlock : CompleteOrthogonalIdempotents normalBlock := by
  have h₇ := (complete_planeBlock (ZMod 7)).map (mapDomainRingHom ℚ firstPlane)
  have h₁₉ := (complete_planeBlock (ZMod 19)).map (mapDomainRingHom ℚ secondPlane)
  exact complete_products h₇ h₁₉

/-- **The 189-block decomposition.** The $189$ group-ring blocks form a complete family of
orthogonal idempotents in $\mathbb Q[G]$.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§5, character idempotents; product realization here)][eisele-margolis2018zassenhaus]. -/
theorem complete_groupBlock : Fintype.card PlaneBlockIndex = 189 ∧
    CompleteOrthogonalIdempotents groupBlock := by
  refine ⟨by simp [PlaneBlockIndex, Fintype.card_prod, Fintype.card_option, ZMod.card], ?_⟩
  exact complete_normalBlock.map (mapDomainRingHom ℚ (SemidirectProduct.inl :
    Multiplicative CoordinateRing →* ExampleGroup))

end MathlibExt.GroupTheory.ZassenhausConjecture
