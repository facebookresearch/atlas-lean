/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.NativeConeSixTermOriginalMaps
public meta import Lean.Elab.Tactic.Omega

/-!
# Original strict source squares act on the native cone homology sequence

An actual square `φ ≫ b = a ≫ ψ` gives the native mapping-cone map and the
native morphism of cone triangles. Homology of those actual maps assembles a
morphism of the original five-arrow sequence. Its connecting square retains
the negative native triangle map and the native degree-plus-one shift chart.

The six components retain the original `a,b` and cone map, and identity and
composition use their actual order. No endpoint or cone-map Iso is assumed.

Source: native cone triangle morphism and homology/shift-map functoriality.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC

namespace CochainComplex.NativeConeSequence

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {I J I' J' I'' J'' : CochainComplex C ℤ}

private theorem homologySourceSquare {K L K' L' : CochainComplex C ℤ}
    (u : K ⟶ L) (v : K' ⟶ L') (a : K ⟶ K') (b : L ⟶ L')
    (h : u ≫ b = a ≫ v) (n : ℤ) :
    homologyMap u n ≫ homologyMap b n = homologyMap a n ≫ homologyMap v n := by
  simpa only [homologyMap_comp] using
    congrArg (fun f : K ⟶ L' => homologyMap f n) h

private theorem coneConnectingSourceSquare
    (φ : I ⟶ J) (ψ : I' ⟶ J') (a : I ⟶ I') (b : J ⟶ J')
    (h : φ ≫ b = a ≫ ψ) (n : ℤ) :
    (HomologicalComplex.homologyFunctor C (.up ℤ) 0).shiftMap
        ((mappingCone.triangle φ).mor₃) n (n + 1) (by omega) ≫
      homologyMap a (n + 1) =
    homologyMap (mappingCone.map φ ψ a b h) n ≫
      (HomologicalComplex.homologyFunctor C (.up ℤ) 0).shiftMap
        ((mappingCone.triangle ψ).mor₃) n (n + 1) (by omega) := by
  have hd : (mappingCone.triangle φ).mor₃ ≫ a⟦(1 : ℤ)⟧' =
      mappingCone.map φ ψ a b h ≫ (mappingCone.triangle ψ).mor₃ :=
    (mappingCone.triangleMap φ ψ a b h).comm₃
  have hh := congrArg
    (fun f : mappingCone φ ⟶ I'⟦(1 : ℤ)⟧ =>
      (HomologicalComplex.homologyFunctor C (.up ℤ) 0).shiftMap
        f n (n + 1) (by omega)) hd
  simpa only [Functor.shiftMap_comp, Functor.shiftMap_comp'] using hh

/-- **The actual original source square gives a morphism of native cone homology sequences.**

For an abelian `C`, original cochain maps `φ,ψ`, actual `a,b` satisfying
`φ ≫ b = a ≫ ψ`, and arbitrary integer `n`, homology of `a,b` and the native
cone map gives a morphism between the literal five-arrow native sequences.
The connecting square comes from the native triangle morphism and shift-map
composition, including the original negative third-arrow sign. No source
component, cone map or resulting sequence map is assumed invertible.

Source: native triangle squares and the native six-component morphism constructor. -/
def nativeConeSixTermSourceMap
    (φ : I ⟶ J) (ψ : I' ⟶ J') (a : I ⟶ I') (b : J ⟶ J')
    (h : φ ≫ b = a ≫ ψ) (n : ℤ) :
    ComposableArrows.mk₅ (homologyMap φ n) (homologyMap (mappingCone.inr φ) n)
        ((HomologicalComplex.homologyFunctor C (.up ℤ) 0).shiftMap
          ((mappingCone.triangle φ).mor₃) n (n + 1) (by omega))
        (homologyMap φ (n + 1)) (homologyMap (mappingCone.inr φ) (n + 1)) ⟶
      ComposableArrows.mk₅ (homologyMap ψ n) (homologyMap (mappingCone.inr ψ) n)
        ((HomologicalComplex.homologyFunctor C (.up ℤ) 0).shiftMap
          ((mappingCone.triangle ψ).mor₃) n (n + 1) (by omega))
        (homologyMap ψ (n + 1)) (homologyMap (mappingCone.inr ψ) (n + 1)) :=
  ComposableArrows.homMk₅ (homologyMap a n) (homologyMap b n)
    (homologyMap (mappingCone.map φ ψ a b h) n)
    (homologyMap a (n + 1)) (homologyMap b (n + 1))
    (homologyMap (mappingCone.map φ ψ a b h) (n + 1))
    (by
      change homologyMap φ n ≫ homologyMap b n = homologyMap a n ≫ homologyMap ψ n
      exact homologySourceSquare φ ψ a b h n
    )
    (by
      change homologyMap (mappingCone.inr φ) n ≫
        homologyMap (mappingCone.map φ ψ a b h) n =
          homologyMap b n ≫ homologyMap (mappingCone.inr ψ) n
      exact homologySourceSquare (mappingCone.inr φ) (mappingCone.inr ψ) b
        (mappingCone.map φ ψ a b h) (mappingCone.triangleMap φ ψ a b h).comm₂ n
    )
    (by
      change (HomologicalComplex.homologyFunctor C (.up ℤ) 0).shiftMap
        ((mappingCone.triangle φ).mor₃) n (n + 1) (by omega) ≫ homologyMap a (n + 1) = _
      exact coneConnectingSourceSquare φ ψ a b h n
    )
    (by
      change homologyMap φ (n + 1) ≫ homologyMap b (n + 1) =
        homologyMap a (n + 1) ≫ homologyMap ψ (n + 1)
      exact homologySourceSquare φ ψ a b h (n + 1)
    )
    (by
      change homologyMap (mappingCone.inr φ) (n + 1) ≫
        homologyMap (mappingCone.map φ ψ a b h) (n + 1) =
          homologyMap b (n + 1) ≫ homologyMap (mappingCone.inr ψ) (n + 1)
      exact homologySourceSquare (mappingCone.inr φ) (mappingCone.inr ψ) b
        (mappingCone.map φ ψ a b h) (mappingCone.triangleMap φ ψ a b h).comm₂ (n + 1)
    )

/-- **The six original source-sequence components are the native homology maps.**

For the same actual square and arbitrary `n`, writing `m` for its native
cone map, the sequence morphism reads as
`Hⁿa,Hⁿb,Hⁿm,Hⁿ⁺¹a,Hⁿ⁺¹b,Hⁿ⁺¹m` at the six objects. This gives the original
component interface without changing the source square or assuming a reader.

Source: the actual native morphism components. -/
theorem nativeConeSixTermSourceMap_components
    (φ : I ⟶ J) (ψ : I' ⟶ J') (a : I ⟶ I') (b : J ⟶ J')
    (h : φ ≫ b = a ≫ ψ) (n : ℤ) :
    let m := nativeConeSixTermSourceMap φ ψ a b h n
    m.app (0 : Fin 6) = homologyMap a n ∧ m.app (1 : Fin 6) = homologyMap b n ∧
      m.app (2 : Fin 6) = homologyMap (mappingCone.map φ ψ a b h) n ∧
      m.app (3 : Fin 6) = homologyMap a (n + 1) ∧ m.app (4 : Fin 6) = homologyMap b (n + 1) ∧
      m.app (5 : Fin 6) = homologyMap (mappingCone.map φ ψ a b h) (n + 1) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The original identity square gives the actual identity sequence morphism.**

For original `φ` and integer `n`, the source-sequence map of the identity
endpoint maps is identity. The native cone map and original homology maps
preserve identity, without an assumed equality of sequence maps.

Source: native cone-map identity and homology functor identity. -/
theorem nativeConeSixTermSourceMap_id (φ : I ⟶ J) (n : ℤ) :
    nativeConeSixTermSourceMap φ φ (𝟙 I) (𝟙 J) (by simp) n = 𝟙 _ := by
  apply ComposableArrows.hom_ext₅ <;>
    simp [nativeConeSixTermSourceMap, mappingCone.map_id, homologyMap_id]

/-- **The original order of strict source-square composition is retained on the native sequence.**

For two actual composable squares from `φ` to `ψ` and from `ψ` to `χ`, the
two sequence morphisms compose to the sequence morphism of `a ≫ a'` and
`b ≫ b'`, with their actual composite square proved by associativity. Both
cone and homology maps use their native composition laws. No invertibility
or expected composite map is supplied.

Source: native cone-map and homology-map composition. -/
theorem nativeConeSixTermSourceMap_comp
    (φ : I ⟶ J) (ψ : I' ⟶ J') (χ : I'' ⟶ J'')
    (a : I ⟶ I') (b : J ⟶ J') (a' : I' ⟶ I'') (b' : J' ⟶ J'')
    (h : φ ≫ b = a ≫ ψ) (h' : ψ ≫ b' = a' ≫ χ) (n : ℤ) :
    nativeConeSixTermSourceMap φ ψ a b h n ≫ nativeConeSixTermSourceMap ψ χ a' b' h' n =
      nativeConeSixTermSourceMap φ χ (a ≫ a') (b ≫ b')
        (by rw [← Category.assoc, h, Category.assoc, h', ← Category.assoc]) n := by
  apply ComposableArrows.hom_ext₅ <;>
    simp [nativeConeSixTermSourceMap, mappingCone.map_comp, homologyMap_comp]

end CochainComplex.NativeConeSequence
