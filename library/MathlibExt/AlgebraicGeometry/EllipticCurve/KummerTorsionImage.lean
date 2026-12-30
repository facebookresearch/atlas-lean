/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.KummerSequence
public import MathlibExt.RepresentationTheory.Homological.ContCohomology.LongExactSequence
public import MathlibExt.RepresentationTheory.Homological.ContCohomology.MapAdditive

/-! # The image of the cohomology of the torsion of an elliptic curve

Let `W'` be an elliptic curve over a field `K`, let `L` be an algebraically closed field that is
an integral extension of `K`, and let `m ≠ 0`. The Kummer sequence
`0 → W'[m](L) → W'(L) → W'(L) → 0` (`WeierstrassCurve.Affine.kummerShortComplex`) satisfies
`TopRep.ContShortExact`, so for `Gal(L/K)` locally compact its long exact sequence of continuous
cohomology is exact at `Hⁿ(Gal(L/K), W'(L))`:
`Hⁿ(Gal(L/K), W'[m](L)) → Hⁿ(Gal(L/K), W'(L)) → Hⁿ(Gal(L/K), W'(L))`. The second map is induced
by multiplication by `m`, and the map on continuous cohomology is additive in the morphism
(`ContinuousCohomology.map_nsmul`), so it is multiplication by `m`. Hence the range of the map
induced by the inclusion of the `m`-torsion is the `m`-torsion submodule of
`Hⁿ(Gal(L/K), W'(L))` (`WeierstrassCurve.Affine.range_map_torsionTopRepι`). For
`L = AlgebraicClosure K` and `n = 1` this is the statement that the image of
`H¹(G_K, E[m]) → H¹(G_K, E)` is `H¹(G_K, E)[m]` (`WeierstrassCurve.range_map_torsionTopRepι`).

The range statements also hold for `m = 0`, so they do not assume `m ≠ 0`: then the inclusion
`W'[0](L) ↪ W'(L)` is an isomorphism and both sides are all of `Hⁿ(Gal(L/K), W'(L))`. The usual
statement for `m ≠ 0` is the special case.
-/

@[expose] public section

open CategoryTheory
open scoped WeierstrassCurve.Affine

universe u

namespace WeierstrassCurve.Affine

variable {K : Type u} [Field K] (W' : Affine K) (L : Type u) [Field L] [Algebra K L]
  [DecidableEq L]

/-- Let `W'` be an elliptic curve over a field `K`, let `L` be an algebraically closed field that
is an integral extension of `K` such that `Gal(L/K)` is locally compact, and let `m` and `n` be
natural numbers. Then the range of the map
`Hⁿ(Gal(L/K), W'[m](L)) → Hⁿ(Gal(L/K), W'(L))` on continuous cohomology induced by the inclusion
`W'.torsionTopRepι L m` of the `m`-torsion points is the `m`-torsion submodule
`Submodule.torsionBy ℤ _ m` of `Hⁿ(Gal(L/K), W'(L))`. The usual statement, for `m ≠ 0`, is the
special case; for `m = 0` the inclusion is an isomorphism and both sides are all of
`Hⁿ(Gal(L/K), W'(L))`. -/
theorem range_map_torsionTopRepι [LocallyCompactSpace Gal(L/K)] [IsAlgClosed L]
    [Algebra.IsIntegral K L] [W'.IsElliptic] {m : ℕ} (n : ℕ) :
    LinearMap.range (ContinuousCohomology.map (X := W'.torsionTopRep L m) (.id _)
        (W'.torsionTopRepι L m) n).hom.toLinearMap =
      Submodule.torsionBy ℤ (continuousCohomology n (W'.pointsTopRep L)) m := by
  rcases eq_or_ne m 0 with rfl | hm
  · -- for `m = 0` the inclusion of the `0`-torsion is an isomorphism
    let e : W'.torsionTopRep L 0 ≅ W'.pointsTopRep L :=
      { hom := W'.torsionTopRepι L 0
        inv := TopRep.ofDiscreteHom
          { toFun := fun P => ⟨P, by simp [Submodule.mem_torsionBy_iff]⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl } fun _ _ => rfl
        hom_inv_id := TopRep.hom_ext rfl
        inv_hom_id := TopRep.hom_ext rfl }
    let F := TopRep.homogeneousCochainsFunctor ℤ Gal(L/K) ⋙
      HomologicalComplex.homologyFunctor _ _ n
    have htop : Submodule.torsionBy ℤ (continuousCohomology n (W'.pointsTopRep L)) (0 : ℕ) = ⊤ := by
      ext x
      simp only [Submodule.mem_torsionBy_iff, Submodule.mem_top, iff_true]
      exact Module.zero_smul x
    rw [htop, LinearMap.range_eq_top]
    intro x
    exact ⟨_, ConcreteCategory.congr_hom (F.mapIso e).inv_hom_id x⟩
  have h := (ContinuousCohomology.mapShortComplex₂_exact
    (W'.kummerShortComplex_contShortExact L hm) n).moduleCat_range_eq_ker
  have hg : W'.pointsTopRepZSMul L m = m • 𝟙 (W'.pointsTopRep L) := TopRep.hom_ext rfl
  ext x
  rw [Submodule.mem_torsionBy_iff]
  refine Iff.trans ?_ (iff_of_eq (congrArg (· = 0) (Nat.cast_smul_eq_nsmul ℤ m x).symm))
  have hx : x ∈ LinearMap.range (ContinuousCohomology.map (X := W'.torsionTopRep L m) (.id _)
        (W'.torsionTopRepι L m) n).hom.toLinearMap ↔
      x ∈ LinearMap.ker (ContinuousCohomology.mapShortComplex₂
        (W'.kummerShortComplex L m) n).g.hom := by
    rw [← h]
    exact Iff.rfl
  refine hx.trans ?_
  change ((TopRep.homogeneousCochainsFunctor ℤ Gal(L/K) ⋙
    HomologicalComplex.homologyFunctor _ _ n).map (W'.pointsTopRepZSMul L m)).hom x = 0 ↔ _
  rw [hg, Functor.map_nsmul, CategoryTheory.Functor.map_id, TopModuleCat.hom_nsmul]
  exact Iff.rfl

end WeierstrassCurve.Affine

namespace WeierstrassCurve

variable {K : Type u} [Field K] (W : WeierstrassCurve K) [DecidableEq (AlgebraicClosure K)]

/-- Let `W` be an elliptic curve over a field `K` such that `Field.absoluteGaloisGroup K` is
locally compact, and let `m` and `n` be natural numbers. Then the range of the
map `Hⁿ(G_K, W[m]) → Hⁿ(G_K, W(AlgebraicClosure K))` on continuous cohomology of
`G_K = Field.absoluteGaloisGroup K` induced by the inclusion of the `m`-torsion points is the
`m`-torsion submodule `Submodule.torsionBy ℤ _ m` of `Hⁿ(G_K, W(AlgebraicClosure K))`. The usual
statement, for `m ≠ 0`, is the special case; for `m = 0` both sides are all of
`Hⁿ(G_K, W(AlgebraicClosure K))`. -/
theorem range_map_torsionTopRepι [LocallyCompactSpace (Field.absoluteGaloisGroup K)]
    [W.IsElliptic] {m : ℕ} (n : ℕ) :
    LinearMap.range (ContinuousCohomology.map (X := W.galoisTorsion m) (.id _)
        (W.toAffine.torsionTopRepι (AlgebraicClosure K) m) n).hom.toLinearMap =
      Submodule.torsionBy ℤ (continuousCohomology n W.galoisPoints) m :=
  have : LocallyCompactSpace Gal(AlgebraicClosure K/K) := ‹_›
  W.toAffine.range_map_torsionTopRepι (AlgebraicClosure K) n

end WeierstrassCurve
