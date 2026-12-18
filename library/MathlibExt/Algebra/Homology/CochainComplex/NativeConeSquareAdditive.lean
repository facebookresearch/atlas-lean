/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.NativeConeSquareCoordinates

/-!
# Additive endpoint calculus for actual native cone squares

Actual sums, differences and integer multiples of commuting endpoint squares
are sent to the corresponding native cone maps. Scalar endpoint squares are
the actual scalar endomorphisms of the cone. These laws make the structural
reader usable independently of any homology, exactness or invertibility claim.

The native cone object, native map, identity law and composition law are reused.
No parallel cone functor or comparison factory is introduced.

Source: derived here.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CochainComplex.NativeConeSquare

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  {I J I' J' : CochainComplex C ℤ} (φ : I ⟶ J) (ψ : I' ⟶ J')
  (a : I ⟶ I') (b : J ⟶ J') (h : φ ≫ b = a ≫ ψ)

/-- **Adding actual endpoint squares adds their native cone maps.**

For a second square `φ ≫ b' = a' ≫ ψ`, the summed endpoints form an actual
square and its native cone map is the sum of the two original cone maps.

Source: derived here. -/
theorem square_add (a' : I ⟶ I') (b' : J ⟶ J')
    (h' : φ ≫ b' = a' ≫ ψ) :
    mappingCone.map φ ψ (a + a') (b + b')
        (by rw [Preadditive.comp_add, Preadditive.add_comp, h, h']) =
      mappingCone.map φ ψ a b h + mappingCone.map φ ψ a' b' h' := by
  ext q
  apply (mappingCone.ext_from_iff (φ := φ) (q + 1) q rfl _ _).2
  constructor <;> simp [mappingCone.map, Preadditive.comp_add, Preadditive.add_comp]

/-- **Negating actual endpoint squares negates the native cone map.**

The negated endpoints satisfy the original commuting relation. Their cone
map is the negative of the original map in the preadditive complex category.

Source: derived here. -/
theorem square_neg :
    mappingCone.map φ ψ (-a) (-b)
        (by rw [Preadditive.comp_neg, Preadditive.neg_comp, h]) =
      -mappingCone.map φ ψ a b h := by
  ext q
  apply (mappingCone.ext_from_iff (φ := φ) (q + 1) q rfl _ _).2
  constructor <;> simp [mappingCone.map, Preadditive.comp_neg, Preadditive.neg_comp]

/-- **Integer scalar multiples retain the actual endpoint square.**

For every integer `s`, multiply the two original endpoint maps by `s`.
The actual commuting square maps to `s` times the original native cone map.
No linearity over an additional coefficient ring is assumed.

Source: derived here. -/
theorem square_zsmul (s : ℤ) :
    mappingCone.map φ ψ (s • a) (s • b)
        (by rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, h]) =
      s • mappingCone.map φ ψ a b h := by
  ext q
  apply (mappingCone.ext_from_iff (φ := φ) (q + 1) q rfl _ _).2
  constructor <;> simp [mappingCone.map, Preadditive.comp_zsmul, Preadditive.zsmul_comp]

/-- **Subtraction of actual endpoint squares is the native map difference.**

For the two commuting squares above, subtract the endpoint maps. The result
is the difference of their native cone maps, keeping the original order.

Source: derived here. -/
theorem square_sub (a' : I ⟶ I') (b' : J ⟶ J')
    (h' : φ ≫ b' = a' ≫ ψ) :
    mappingCone.map φ ψ (a - a') (b - b')
        (by rw [Preadditive.comp_sub, Preadditive.sub_comp, h, h']) =
      mappingCone.map φ ψ a b h - mappingCone.map φ ψ a' b' h' := by
  simp only [sub_eq_add_neg, square_add, square_neg]

/-- **Scalar identity endpoints give the actual scalar identity on the cone.**

For an actual cochain map `φ` and any integer `s`, the two scalar identity
endpoint maps form a commuting square. Its native cone map is exactly
`s • 𝟙 (mappingCone φ)`. This law will be read by native homology functors.

Source: derived here. -/
theorem scalar_square (s : ℤ) :
    mappingCone.map φ φ (s • 𝟙 I) (s • 𝟙 J)
        (by simp [Preadditive.comp_zsmul, Preadditive.zsmul_comp]) =
      s • 𝟙 (mappingCone φ) := by
  simpa only [mappingCone.map_id] using
    square_zsmul φ φ (𝟙 I) (𝟙 J) (by simp) s

/-- **A left endpoint isomorphism and a right endpoint isomorphism earn a cone Iso.**

For the actual square, assume only that `a,b` themselves are isomorphisms.
Their inverses satisfy the reversed actual square, and the native map
composition laws make the original cone map invertible. The desired cone
isomorphism is not supplied as a hypothesis or a new factory.

Source: derived here. -/
theorem square_isIso_of_endpoints [IsIso a] [IsIso b] :
    IsIso (mappingCone.map φ ψ a b h) := by
  have hi : ψ ≫ inv b = inv a ≫ φ := by
    apply (cancel_epi a).1
    rw [← Category.assoc, ← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    simp only [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  let r := mappingCone.map ψ φ (inv a) (inv b) hi
  have hr : mappingCone.map φ ψ a b h ≫ r = 𝟙 _ := by
    dsimp [r]
    rw [← mappingCone.map_comp]
    simp only [IsIso.hom_inv_id, mappingCone.map_id]
  have hl : r ≫ mappingCone.map φ ψ a b h = 𝟙 _ := by
    dsimp [r]
    rw [← mappingCone.map_comp]
    simp only [IsIso.inv_hom_id, mappingCone.map_id]
  exact ⟨⟨r, hr, hl⟩⟩

end CochainComplex.NativeConeSquare
